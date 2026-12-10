/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership.Count
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.BoolClosure
public import CSLibExt.Computability.Complexity.PairProjection
public import CSLibExt.Computability.Complexity.PairEncodingConverter
public import MathlibExt.Computability.TuringMachine.Iteration
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
# The permanent of a 0-1 matrix is in #P

`permValue` sends a bit string decoding to a dimension `n` and `n²` entries `0` or `1` to the
permanent of that matrix, and every other bit string to `0`; its body is that of `permFun` in the
statement of Valiant's theorem. It is in `#P` (`permValue_mem_sharpP`): with certificates of the
input's length, the verifier `Membership.verifier` accepts exactly the permutation matrices of the
permutations `σ` with every entry `(i, σ i)` equal to `1`, padded with `false`
(`Membership.verifier_iff`, `Membership.permValue_eq_ncard`). The verifier is a composition of
finite-state scans and two bounded iterations of finite-state scans, so it runs in polynomial time
(`Membership.isPolyTime_verifier`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- **Permanent of an encoded 0-1 matrix.** For a bitstring $x$ that decodes to a pair $(n, e)$ of
a natural number $n$ and a list $e = (e_0, \dots, e_{m-1})$ of natural numbers with $m = n^2$
and every $e_j \le 1$, the value at $x$ is the permanent
$\sum_{\sigma} \prod_{i < n} e_{in + \sigma(i)}$ of the $n \times n$ matrix with entries $e$ in
row-major order, the sum running over all permutations $\sigma$ of $\{0, \dots, n - 1\}$. For
every other bitstring the value is $0$. -/
noncomputable def permValue (x : List Bool) : ℕ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ) x with
  | some (n, entries) =>
    if entries.length = n * n ∧ ∀ e ∈ entries, e ≤ 1 then
      (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
        (Finset.univ : Finset (Fin n)).prod
          (fun i => entries.getD (i.val * n + (σ i).val) 0))
    else 0
  | none => 0

namespace Membership

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **0-1 matrix inputs.** A bit string $x$ is a 0-1 matrix input with dimension block `nb` and
entry blocks `bs` when $x$ is the self-delimited form of `nb` followed by the self-delimited forms
of the bit strings in `bs`, each of which is `[]` or `[true]`. -/
def Valid (x : List Bool) (nb : List Bool) (bs : List (List Bool)) : Prop :=
  x = delimit nb ++ (bs.map delimit).flatten ∧ ∀ b ∈ bs, b = [] ∨ b = [true]

/-- The dimension block and the entry blocks of a 0-1 matrix input are unique. -/
theorem valid_unique {x nb nb' : List Bool} {bs bs' : List (List Bool)} (h : Valid x nb bs)
    (h' : Valid x nb' bs') : nb' = nb ∧ bs' = bs := by
  have h1 := undelimit_delimit nb ((bs.map delimit).flatten)
  rw [← h.1, h'.1, undelimit_delimit] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  refine ⟨h1.1, ?_⟩
  have h2 := undelimitBlocks_flatten_delimit bs
  rw [← h1.2, undelimitBlocks_flatten_delimit] at h2
  exact Option.some.inj h2

/-- A 0-1 matrix input has at least as many bits as entry blocks. -/
theorem length_le_of_valid {x nb : List Bool} {bs : List (List Bool)} (h : Valid x nb bs) :
    bs.length ≤ x.length := by
  rw [h.1, List.length_append]
  have := length_le_length_flatten_delimit bs
  omega

/-- For entry blocks each `[]` or `[true]` and a position $k$ among them, the decoded entry at $k$
is $1$ when the entry bit at $k$ is `true` and $0$ otherwise. -/
theorem getD_decode (bs : List (List Bool)) (hbs : ∀ b ∈ bs, b = [] ∨ b = [true]) (k : ℕ)
    (hk : k < bs.length) :
    (bs.map Computability.decodeNat).getD k 0 =
      if (bs.map fun b => !b.isEmpty)[k]? = some true then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem hk]
  rcases hbs _ (List.getElem_mem hk) with h | h <;> simp [h] <;> rfl

/-- **The permanent counts accepted certificates.** If a test $V$ on bit strings accepts a bit
string $w$ as long as $x$ exactly when $x$ is a 0-1 matrix input and $w$ is accepted for its
dimension and entry bits, then the value of `permValue` at $x$ is the number of bit strings of
length $|x|$ that $V$ accepts. -/
theorem permValue_eq_ncard (x : List Bool) (V : List Bool → Bool)
    (hV : ∀ w : List Bool, w.length = x.length → (V w = true ↔ ∃ nb bs, Valid x nb bs ∧
      Target (Computability.decodeNat nb) (bs.map fun b => !b.isEmpty) w)) :
    permValue x = Set.ncard {w : Fin x.length → Bool | V (List.ofFn w) = true} := by
  by_cases hs : ∃ nb bs, Valid x nb bs
  · obtain ⟨nb, bs, hv⟩ := hs
    set n := Computability.decodeNat nb
    set E := bs.map fun b => !b.isEmpty with hE
    have hset : {w : Fin x.length → Bool | V (List.ofFn w) = true} =
        {w : Fin x.length → Bool | Target n E (List.ofFn w)} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      rw [hV _ (by simp)]
      constructor
      · rintro ⟨nb', bs', hv', ht⟩
        obtain ⟨rfl, rfl⟩ := valid_unique hv hv'
        exact ht
      · exact fun ht => ⟨nb, bs, hv, ht⟩
    have hdec : bitDecode (α := ℕ × List ℕ) x = some (n, bs.map Computability.decodeNat) :=
      (decode_pair x _ _).mpr ⟨nb, bs, hv.1, rfl, rfl⟩
    have hle : ∀ e ∈ bs.map Computability.decodeNat, e ≤ 1 := by
      intro e he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
      exact (decodeNat_le_one b).mpr (hv.2 b hb)
    rw [hset, permValue, hdec]
    simp only [List.length_map]
    by_cases hn : bs.length = n * n
    · rw [ite_eq_left ⟨hn, hle⟩, ncard_target n E x.length (by simp [hE, hn])
        (hn ▸ length_le_of_valid hv)]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_congr rfl fun i _ => getD_decode bs hv.2 _ (by
        rw [hn]
        have := i.isLt
        have := (σ i).isLt
        nlinarith), Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies, hE]
    · rw [ite_eq_right (fun h => hn h.1)]
      symm
      rw [Set.ncard_eq_zero]
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ht => hn (by simpa [hE] using ht.1)
  · push Not at hs
    have hset : {w : Fin x.length → Bool | V (List.ofFn w) = true} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hV _ (by simp)]
      rintro ⟨nb, bs, hv, -⟩
      exact hs nb bs hv
    rw [hset, Set.ncard_empty, permValue]
    cases hd : bitDecode (α := ℕ × List ℕ) x with
    | none => rfl
    | some p =>
      obtain ⟨n, es⟩ := p
      obtain ⟨nb, bs, hx, -, rfl⟩ := (decode_pair x n es).mp hd
      simp only
      rw [ite_eq_right]
      rintro ⟨-, hle⟩
      exact hs nb bs ⟨hx, fun b hb => (decodeNat_le_one b).mp (hle _ (List.mem_map_of_mem hb))⟩

/-! ### The verifier -/

/-- The canonical encoding of a bit string is three times as long as the string. -/
theorem length_bitEncode_list (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
    Cslib.Complexity.DenseSAT.Converter.encSnd]
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- **Unpacking a pair.** The self-delimited form of the bits of the first field of a bit string,
followed by the self-delimited form of the bits of the rest, both read through `unframeBits`. -/
def unpack (s : List Bool) : List Bool :=
  delimit (unframeBits (field true false s)) ++ delimit (unframeBits (field false true s))

/-- On the canonical encoding of a pair $(x, w)$ of bit strings, unpacking gives the
self-delimited form of $x$ followed by that of $w$. -/
theorem unpack_bitEncode (x w : List Bool) :
    unpack (bitEncode (x, w)) = delimit x ++ delimit w := by
  change delimit (unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w))) ++
    delimit (unframeBits (field false true (delimit (bitEncode x) ++ bitEncode w))) = _
  simp [field_delimit, unframeBits_encode]

/-- Unpacking a pair is polynomial-time. -/
theorem isPolyTime_unpack : IsPolyTime unpack := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h1 : IsPolyTime (fun s => delimit (unframeBits (field true false s))) :=
    ((polyField true false).comp hu).comp polyDelimit
  have h2 : IsPolyTime (fun s => delimit (unframeBits (field false true s))) :=
    ((polyField false true).comp hu).comp polyDelimit
  exact polyAppend h1 h2

/-- **Loop A.** The raw counting step applied $|e(b)| + 1$ times to a bit string $b$, where $e(b)$
is the canonical encoding of $b$. -/
def iterA (b : List Bool) : List Bool := rawA^[(bitEncode b).length + 1] b

/-- **Loop B.** The raw entry step applied $|e(b)| + 1$ times to a bit string $b$, where $e(b)$ is
the canonical encoding of $b$. -/
def iterB (b : List Bool) : List Bool := rawB^[(bitEncode b).length + 1] b

/-- Loop A is polynomial-time. -/
theorem isPolyTime_iterA : IsPolyTime iterA :=
  IsPolyTime.iterate (f := rawA) (isPolyTime_lift stepA (fun _ => []) .a0) 12 fun b => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := rawA_length_le b
    omega

/-- Loop B is polynomial-time. -/
theorem isPolyTime_iterB : IsPolyTime iterB :=
  IsPolyTime.iterate (f := rawB) (isPolyTime_lift stepB (fun _ => []) .cpy) 24 fun b => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := rawB_length_le b
    omega

/-- **The raw core of the verifier.** On a bit string: unpacking, the raw initial scan, loop A,
loop B and the raw final check, in this order. -/
def coreRaw (s : List Bool) : List Bool := rawF (iterB (iterA (raw1 (unpack s))))

/-- The raw core of the verifier is polynomial-time. -/
theorem isPolyTime_coreRaw : IsPolyTime coreRaw :=
  (((isPolyTime_unpack.comp (isPolyTime_lift step1 (fun _ => []) (.n0 none))).comp
    isPolyTime_iterA).comp isPolyTime_iterB).comp (isPolyTime_lift stepF finF .k0)

/-- **The core of the verifier.** On a pair of bit strings, the first bit of the raw core applied
to its canonical encoding (`false` if there is none). -/
def core (q : List Bool × List Bool) : Bool := (coreRaw (bitEncode q)).headD false

/-- On the canonical encoding of a pair, the raw core outputs the canonical encoding of the core's
value. -/
theorem coreRaw_bitEncode (q : List Bool × List Bool) :
    coreRaw (bitEncode q) = bitEncode (core q) := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (rawF_length (iterB (iterA (raw1 (unpack
    (bitEncode q))))))
  change rawF _ = [(rawF _).headD false]
  rw [hb]
  rfl

/-- The core of the verifier is polynomial-time. -/
theorem isPolyTime_core : IsPolyTime core := polyEncoded isPolyTime_coreRaw coreRaw_bitEncode

/-- The syntax check of 0-1 matrix inputs is polynomial-time. -/
theorem isPolyTime_syntaxOk : IsPolyTime syntaxOk := by
  let step : QV → Bool → QV × List Bool := fun q b => (stepV q b, [])
  let fin : QV → List Bool := fun q => [decide (q = .e0)]
  have hs : ∀ (s : List Bool) (q : QV), scan step fin q s = fin (s.foldl stepV q) := by
    intro s
    induction s with
    | nil => intro q; rfl
    | cons b s ih => intro q; exact ih (stepV q b)
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    IsPolyTime.comp isPolyTime_dup (isPolyTime_heads fun a _ => a)
  have h := IsPolyTime.comp (polyScan step fin QV.a) head
  have e : (fun x : List Bool => x.headD false) ∘ scan step fin QV.a = syntaxOk := by
    funext s
    rw [Function.comp_apply, hs]
    rfl
  exact e ▸ h

/-- **The verifier for the permanent.** A pair $(x, w)$ of bit strings is accepted when $x$
passes the syntax check and the core accepts $(x, w)$. -/
def verifier (q : List Bool × List Bool) : Bool := syntaxOk q.1 && core q

/-- The verifier for the permanent is polynomial-time. -/
theorem isPolyTime_verifier : IsPolyTime verifier :=
  polyCombinePair (Cslib.Complexity.isPolyTime_fst.comp isPolyTime_syntaxOk) isPolyTime_core

/-- **Certificates accepted by the verifier.** For bit strings $x$ and $w$ of the same length, the
verifier accepts $(x, w)$ exactly when $x$ is a 0-1 matrix input with dimension block `nb` and
entry blocks `bs`, and $w$ is the permutation matrix of a permutation $\sigma$ of
$\{0, \dots, n - 1\}$, followed by bits `false`, where $n$ is the binary value of `nb` and the
matrix has $n^2$ entries, all $(i, \sigma(i))$ equal to $1$. -/
theorem verifier_iff (x w : List Bool) (hw : w.length = x.length) :
    verifier (x, w) = true ↔ ∃ nb bs, Valid x nb bs ∧
      Target (Computability.decodeNat nb) (bs.map fun b => !b.isEmpty) w := by
  have hcore : core (x, w) = true ↔ coreRaw (bitEncode (x, w)) = [true] := by
    rw [coreRaw_bitEncode, show bitEncode (core (x, w)) = [core (x, w)] from rfl]
    simp
  simp only [verifier, Bool.and_eq_true, hcore]
  have hraw : coreRaw (bitEncode (x, w)) = coreN
      ((bitEncode (raw1 (delimit x ++ delimit w))).length + 1)
      ((bitEncode (rawA^[(bitEncode (raw1 (delimit x ++ delimit w))).length + 1]
        (raw1 (delimit x ++ delimit w)))).length + 1) (delimit x ++ delimit w) := by
    rw [coreRaw, unpack_bitEncode]
    rfl
  rw [hraw]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨nb, bs, hx, hbs⟩ := (syntaxOk_iff x).mp hs
    have hlen : bs.length ≤ w.length := hw ▸ length_le_of_valid ⟨hx, hbs⟩
    subst hx
    exact ⟨nb, bs, ⟨rfl, hbs⟩, (coreN_spec nb bs hbs w hlen _ _
      (by simp only [length_bitEncode_list]; omega)
      (by simp only [length_bitEncode_list]; omega)).mp hc⟩
  · rintro ⟨nb, bs, ⟨hx, hbs⟩, ht⟩
    have hlen : bs.length ≤ w.length := hw ▸ length_le_of_valid ⟨hx, hbs⟩
    refine ⟨(syntaxOk_iff x).mpr ⟨nb, bs, hx, hbs⟩, ?_⟩
    subst hx
    exact (coreN_spec nb bs hbs w hlen _ _
      (by simp only [length_bitEncode_list]; omega)
      (by simp only [length_bitEncode_list]; omega)).mpr ht

end Membership

/-- **The permanent of a 0-1 matrix is in #P.** The function `permValue`, which sends a bitstring
encoding a square 0-1 matrix to its permanent and every other bitstring to $0$, is in $\#P$. -/
theorem permValue_mem_sharpP : permValue ∈ SharpP :=
  ⟨Polynomial.X, Membership.verifier, Membership.isPolyTime_verifier, fun x => by
    rw [Polynomial.eval_X]
    exact Membership.permValue_eq_ncard x (fun w => Membership.verifier (x, w))
      (fun w hw => Membership.verifier_iff x w hw)⟩

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
