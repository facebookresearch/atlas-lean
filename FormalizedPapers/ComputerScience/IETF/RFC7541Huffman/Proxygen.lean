/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/Huffman.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-
Model of Proxygen's HPACK Huffman codec, `proxygen/lib/http/codec/compress/Huffman.cpp`.
Each definition's comment names its Huffman.cpp lines. The decoder's 46 x 256 node table is built by transcribing `buildTree`, `insert` and
`fillIndex`; the decoder transcribes `HuffTree::decode` with its `uint32_t` arithmetic.
The loops read the input by index and append to their output lists, as the C++ reads through a
pointer and appends through `QueueAppender`; the model serves the relation theorems and the kernel
checks on short strings such as Appendix C's, not as a codec, so its list costs are not the C++'s.
-/
import FormalizedPapers.ComputerScience.IETF.RFC7541Huffman.Spec
import FormalizedPapers.ComputerScience.IETF.RFC7541Huffman.ArrayModel

namespace Rfc7541.Huffman.Proxygen

/-- `s_codesTable` (Huffman.cpp:224-267), as written in the source. -/
def codesTable : List UInt32 := [
    0x1ff8, 0x7fffd8, 0xfffffe2, 0xfffffe3, 0xfffffe4, 0xfffffe5,
    0xfffffe6, 0xfffffe7, 0xfffffe8, 0xffffea, 0x3ffffffc, 0xfffffe9,
    0xfffffea, 0x3ffffffd, 0xfffffeb, 0xfffffec, 0xfffffed, 0xfffffee,
    0xfffffef, 0xffffff0, 0xffffff1, 0xffffff2, 0x3ffffffe, 0xffffff3,
    0xffffff4, 0xffffff5, 0xffffff6, 0xffffff7, 0xffffff8, 0xffffff9,
    0xffffffa, 0xffffffb, 0x14, 0x3f8, 0x3f9, 0xffa,
    0x1ff9, 0x15, 0xf8, 0x7fa, 0x3fa, 0x3fb,
    0xf9, 0x7fb, 0xfa, 0x16, 0x17, 0x18,
    0x0, 0x1, 0x2, 0x19, 0x1a, 0x1b,
    0x1c, 0x1d, 0x1e, 0x1f, 0x5c, 0xfb,
    0x7ffc, 0x20, 0xffb, 0x3fc, 0x1ffa, 0x21,
    0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62,
    0x63, 0x64, 0x65, 0x66, 0x67, 0x68,
    0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e,
    0x6f, 0x70, 0x71, 0x72, 0xfc, 0x73,
    0xfd, 0x1ffb, 0x7fff0, 0x1ffc, 0x3ffc, 0x22,
    0x7ffd, 0x3, 0x23, 0x4, 0x24, 0x5,
    0x25, 0x26, 0x27, 0x6, 0x74, 0x75,
    0x28, 0x29, 0x2a, 0x7, 0x2b, 0x76,
    0x2c, 0x8, 0x9, 0x2d, 0x77, 0x78,
    0x79, 0x7a, 0x7b, 0x7ffe, 0x7fc, 0x3ffd,
    0x1ffd, 0xffffffc, 0xfffe6, 0x3fffd2, 0xfffe7, 0xfffe8,
    0x3fffd3, 0x3fffd4, 0x3fffd5, 0x7fffd9, 0x3fffd6, 0x7fffda,
    0x7fffdb, 0x7fffdc, 0x7fffdd, 0x7fffde, 0xffffeb, 0x7fffdf,
    0xffffec, 0xffffed, 0x3fffd7, 0x7fffe0, 0xffffee, 0x7fffe1,
    0x7fffe2, 0x7fffe3, 0x7fffe4, 0x1fffdc, 0x3fffd8, 0x7fffe5,
    0x3fffd9, 0x7fffe6, 0x7fffe7, 0xffffef, 0x3fffda, 0x1fffdd,
    0xfffe9, 0x3fffdb, 0x3fffdc, 0x7fffe8, 0x7fffe9, 0x1fffde,
    0x7fffea, 0x3fffdd, 0x3fffde, 0xfffff0, 0x1fffdf, 0x3fffdf,
    0x7fffeb, 0x7fffec, 0x1fffe0, 0x1fffe1, 0x3fffe0, 0x1fffe2,
    0x7fffed, 0x3fffe1, 0x7fffee, 0x7fffef, 0xfffea, 0x3fffe2,
    0x3fffe3, 0x3fffe4, 0x7ffff0, 0x3fffe5, 0x3fffe6, 0x7ffff1,
    0x3ffffe0, 0x3ffffe1, 0xfffeb, 0x7fff1, 0x3fffe7, 0x7ffff2,
    0x3fffe8, 0x1ffffec, 0x3ffffe2, 0x3ffffe3, 0x3ffffe4, 0x7ffffde,
    0x7ffffdf, 0x3ffffe5, 0xfffff1, 0x1ffffed, 0x7fff2, 0x1fffe3,
    0x3ffffe6, 0x7ffffe0, 0x7ffffe1, 0x3ffffe7, 0x7ffffe2, 0xfffff2,
    0x1fffe4, 0x1fffe5, 0x3ffffe8, 0x3ffffe9, 0xffffffd, 0x7ffffe3,
    0x7ffffe4, 0x7ffffe5, 0xfffec, 0xfffff3, 0xfffed, 0x1fffe6,
    0x3fffe9, 0x1fffe7, 0x1fffe8, 0x7ffff3, 0x3fffea, 0x3fffeb,
    0x1ffffee, 0x1ffffef, 0xfffff4, 0xfffff5, 0x3ffffea, 0x7ffff4,
    0x3ffffeb, 0x7ffffe6, 0x3ffffec, 0x3ffffed, 0x7ffffe7, 0x7ffffe8,
    0x7ffffe9, 0x7ffffea, 0x7ffffeb, 0xffffffe, 0x7ffffec, 0x7ffffed,
    0x7ffffee, 0x7ffffef, 0x7fffff0, 0x3ffffee]

/-- `s_bitsTable` (Huffman.cpp:269-283), as written in the source. -/
def bitsTable : List UInt8 := [
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28, 28, 28, 28,
    28, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28, 6, 10, 10, 12, 13, 6,
    8, 11, 10, 10, 8, 11, 8, 6, 6, 6, 5, 5, 5, 6, 6, 6, 6, 6, 6,
    6, 7, 8, 15, 6, 12, 10, 13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14,
    6, 15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5, 6, 7,
    6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28, 20, 22, 20, 20, 22,
    22, 22, 23, 22, 23, 23, 23, 23, 23, 24, 23, 24, 24, 22, 23, 24, 23, 23, 23,
    23, 21, 22, 23, 22, 23, 23, 24, 22, 21, 20, 22, 22, 23, 23, 21, 23, 22, 22,
    24, 21, 22, 23, 23, 21, 21, 22, 21, 23, 22, 23, 23, 20, 22, 22, 22, 23, 22,
    22, 23, 26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25, 19,
    21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28, 27, 27, 27, 20, 24, 20, 21,
    22, 21, 21, 23, 22, 22, 25, 25, 24, 24, 26, 23, 26, 27, 26, 26, 27, 27, 27,
    27, 27, 28, 27, 27, 27, 27, 27, 26]

/-- `HuffNode` (Huffman.h:31-45): the union `data` holds `ch` for a leaf and
`superNodeIndex` for a branch; `bits` is the 4-bit field `metadata.bits`. -/
structure HuffNode where
  /-- `data`: the character of a leaf, or the index of the super node a branch leads to. -/
  data : UInt8
  /-- `metadata.bits`: the number of bits a leaf consumes. -/
  bits : Nat
  /-- `metadata.isSuperNode`: the node is a branch to another super node. -/
  isSuperNode : Bool
  deriving DecidableEq, Repr

/-- The zero-initialized node: `data{0}`, `metadata{.bits = 0, .isSuperNode = false}`. -/
def HuffNode.empty : HuffNode := ⟨0, 0, false⟩

/-- `HuffNode::isLeaf` (Huffman.h:42-44). -/
def HuffNode.isLeaf (n : HuffNode) : Bool := !n.isSuperNode

/-- `SuperHuffNode table_[46]` (Huffman.h:156), each `HuffNode index[256]`: 46 rows of a
64-row tree, each row a 256-entry tree (`BTree`, `ArrayModel.lean`). -/
abbrev Table := BTree (BTree HuffNode)

/-- `table_` before any insertion: every node zero-initialized (64 super nodes of 256 nodes; indices
from 46 up are outside `table_[46]` and are never written). -/
def emptyTable : Table := BTree.replicate (BTree.replicate HuffNode.empty 8) 6

/-- Updates node `k` of super node `sn`; `none` for an index outside `table_[46]` or
`index[256]`, which is undefined behavior in C++. -/
def Table.update (t : Table) (sn k : Nat) (f : HuffNode → HuffNode) : Option Table :=
  if sn < 46 ∧ k < 256 then some (t.modify sn fun row => row.modify k f) else none

/-- Reads node `k` of super node `sn`; `none` for an out-of-range index. -/
def Table.get? (t : Table) (sn k : Nat) : Option HuffNode :=
  if sn < 46 ∧ k < 256 then some ((t.get sn).get k) else none

/-- `HuffTree::fillIndex` (Huffman.cpp:129-144), with `rem = 8 - level`. -/
def fillIndex (sn : Nat) (bits ch : UInt8) : Nat → UInt32 → Table → Option Table
  | 0, code, t => t.update sn code.toNat fun n => { n with data := ch, bits := bits.toNat % 16 }
  | rem + 1, code, t =>
    let code := code <<< 1
    (fillIndex sn bits ch rem (code ||| 0) t).bind (fillIndex sn bits ch rem (code ||| 1))

/-- The `while (bits > 8)` loop of `HuffTree::insert` (Huffman.cpp:100-113) with fuel; a code
has at most 30 bits, so three iterations suffice, and `buildTree_nodes` shows that no insertion
runs out. -/
def insertLoop (ch : UInt8) : Nat → Table × UInt32 → Nat → UInt32 → UInt8 → Option (Table × UInt32)
  | fuel, (t, nodes), sn, code, bits =>
    if bits > 8 then
      match fuel with
      | 0 => none
      | fuel + 1 =>
        let mask : UInt32 := 0xFF <<< (bits - 8).toUInt32
        let x := (code &&& mask) >>> (bits - 8).toUInt32
        match t.get? sn x.toNat with
        | none => none
        | some node =>
          let marked :=
            if node.isLeaf then
              let nodes := nodes + 1
              (t.update sn x.toNat fun n => { n with isSuperNode := true, data := nodes.toUInt8 }).map
                (·, nodes)
            else some (t, nodes)
          match marked with
          | none => none
          | some (t, nodes) =>
            match t.get? sn x.toNat with
            | none => none
            | some node => insertLoop ch fuel (t, nodes) node.data.toNat (code &&& ~~~mask) (bits - 8)
    else (fillIndex sn bits ch (8 - bits.toNat) code t).map (·, nodes)

/-- `HuffTree::insert` (Huffman.cpp:98-116). -/
def insert (st : Table × UInt32) (code : UInt32) (bits ch : UInt8) : Option (Table × UInt32) :=
  insertLoop ch 3 st 0 code bits

/-- `HuffTree::buildTree` (Huffman.cpp:149-154): inserts symbols `0, …, 255` in order;
`nodes_` starts at 0 (Huffman.h:150). -/
def buildTree : Option (Table × UInt32) :=
  (List.range 256).foldl (fun acc i => acc.bind fun st =>
    insert st (codesTable.getD i 0) (bitsTable.getD i 0) i.toUInt8) (some (emptyTable, 0))

/-- The built table (`emptyTable` if the build failed, which `buildTree_nodes` rules out). -/
def table : Table := (buildTree.getD (emptyTable, 0)).1

/-- Locals of `HuffTree::decode` (Huffman.cpp:44-50): `snode` as an index into `table_`,
`w`, `wbits` and `i`, and the characters appended to `literal` so far (the 1024-byte
`outBuf` batching at 49-77 and 88-90 only groups appends). -/
structure DecodeState where
  /-- `snode`, as an index into `table_`. -/
  sn : Nat
  /-- `w`, the bit buffer. -/
  w : UInt32
  /-- `wbits`, the number of valid bits in `w`. -/
  wbits : UInt32
  /-- `i`, the index of the next input octet. -/
  i : Nat
  /-- The characters appended to `literal` so far. -/
  out : List UInt8
  deriving DecidableEq, Repr

/-- One iteration of the `while` loop body (Huffman.cpp:52-86). `buf` holds the `size` input
octets; `none` for an out-of-range table read. -/
def decodeStep (t : Table) (buf : List UInt8) (st : DecodeState) : Option DecodeState :=
  -- lines 53-57: load one octet when fewer than 8 bits are buffered
  let (w, wbits, i) :=
    if st.i < buf.length ∧ st.wbits < 8 then
      ((st.w <<< 8) ||| (buf.getD st.i 0).toUInt32, st.wbits + 8, st.i + 1)
    else (st.w, st.wbits, st.i)
  -- lines 59-68: the 8-bit key; at the end of the buffer, pad with one bits
  let (key, w, wbits) :=
    if wbits ≥ 8 then (w >>> (wbits - 8), w, wbits)
    else
      let xbits : UInt8 := 8 - wbits.toUInt8
      let w := (w <<< xbits.toUInt32) ||| ((1 <<< xbits.toUInt32) - 1)
      (w, w, (8 : UInt32))
  -- lines 70-86: look up, then emit and return to the root, or descend one level
  (t.get? st.sn key.toNat).map fun node =>
    if node.isLeaf then
      let wbits := wbits - node.bits.toUInt32
      { sn := 0, w := w &&& ((1 <<< wbits) - 1), wbits, i, out := st.out ++ [node.data] }
    else
      let wbits := wbits - 8
      { sn := node.data.toNat, w := w &&& ((1 <<< wbits) - 1), wbits, i, out := st.out }

/-- The loop `while (i < size || wbits > 0)` (Huffman.cpp:51) with fuel; `none` if the fuel
runs out or a table read is out of range. -/
def decodeLoop (t : Table) (buf : List UInt8) : Nat → DecodeState → Option DecodeState
  | 0, _ => none
  | fuel + 1, st =>
    if st.i < buf.length ∨ st.wbits > 0 then (decodeStep t buf st).bind (decodeLoop t buf fuel)
    else some st

/-- Fuel for `decodeLoop`: every iteration that does not consume a bit is followed by one
that consumes eight, so `16 * (size + 1)` iterations suffice. -/
def decodeFuel (buf : List UInt8) : Nat := 16 * (buf.length + 1)

/-- `HuffTree::decode` (Huffman.cpp:38-92) on the built table: the return value and the
appended characters. The function returns `true` on its only return path (line 91). -/
def decode (buf : List UInt8) : Option (Bool × List UInt8) :=
  (decodeLoop table buf (decodeFuel buf) ⟨0, 0, 0, 0, []⟩).map fun st => (true, st.out)

/-- Locals of `HuffTree::encode` (Huffman.cpp:158-162) and the octets appended to `buf`. -/
structure EncodeState where
  /-- `w`, the bit buffer. -/
  w : UInt32
  /-- `wbits`, the number of bits in `w`. -/
  wbits : UInt8
  /-- `totalBytes`, the number of octets written. -/
  totalBytes : UInt32
  /-- The octets appended to `buf`. -/
  out : List UInt8
  deriving DecidableEq, Repr

/-- `QueueAppender::writeBE<uint32_t>`: four octets, most significant first. -/
def beOctets (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- One iteration of the encode loop (Huffman.cpp:163-182). -/
def encodeStep (st : EncodeState) (ch : UInt8) : EncodeState :=
  let code := codesTable.getD ch.toNat 0
  let bits := bitsTable.getD ch.toNat 0
  if st.wbits.toNat + bits.toNat < 32 then
    { st with w := (st.w <<< bits.toUInt32) ||| code, wbits := st.wbits + bits }
  else
    let xbits : UInt8 := st.wbits + bits - 32
    let w := (st.w <<< (bits - xbits).toUInt32) ||| (code >>> xbits.toUInt32)
    { w := code &&& ((1 <<< xbits.toUInt32) - 1), wbits := xbits,
      totalBytes := st.totalBytes + 4, out := st.out ++ beOctets w }

/-- `HuffTree::encode` (Huffman.cpp:156-203): the octets appended and the returned count. -/
def encode (literal : List UInt8) : List UInt8 × UInt32 :=
  let st := literal.foldl encodeStep ⟨0, 0, 0, []⟩
  -- lines 184-190: pad with one bits to an octet boundary
  let (w, wbits) :=
    if st.wbits &&& 7 ≠ 0 then
      let padbits : UInt8 := 8 - (st.wbits &&& 7)
      ((st.w <<< padbits.toUInt32) ||| ((1 <<< padbits.toUInt32) - 1), st.wbits + padbits)
    else (st.w, st.wbits)
  -- lines 192-201: the leftover 1 to 4 octets, aligned to the most significant bit
  if wbits > 0 then
    let bytes := wbits >>> 3
    let w := w <<< (32 - wbits).toUInt32
    (st.out ++ (beOctets w).take bytes.toNat, st.totalBytes + bytes.toUInt32)
  else (st.out, st.totalBytes)

/-- `HuffTree::getEncodeSize` (Huffman.cpp:205-217), with its `uint32_t` bit count. -/
def getEncodeSize (literal : List UInt8) : UInt32 :=
  let totalBits := literal.foldl (fun acc ch => acc + (bitsTable.getD ch.toNat 0).toUInt32) 0
  let size := totalBits >>> 3
  if totalBits &&& 7 ≠ 0 then size + 1 else size

end Rfc7541.Huffman.Proxygen
