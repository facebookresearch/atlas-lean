/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.PagedAddressTranslation
public import Mathlib.Logic.Function.Basic

/-!
# Consistency of translation lookaside buffers under shootdown

Multi-core paged address translation: one page table per address-space identifier and one
tagged TLB per core. Translation steps reuse `translate` on the running address space's
slice; shootdown steps change one entry and invalidate that `(asid, vpn)` pair on every
core atomically; context-switch steps retarget a core, either flushing its TLB or keeping
tagged entries used only for the running identifier.
-/

@[expose] public section

namespace Cslib.Semantics.PagedAddressTranslation

abbrev Asid := Nat

abbrev Tlb := Asid × Nat → Option Mapping

structure System (nCores : Nat) where
  tables : Asid → PageTable
  tlbs : Fin nCores → Tlb
  running : Fin nCores → Asid

def System.slice {nCores : Nat} (s : System nCores) (c : Fin nCores) : Cache :=
  fun page => s.tlbs c (s.running c, page)

def System.Agrees {nCores : Nat} (s : System nCores) : Prop :=
  ∀ (c : Fin nCores) (asid : Asid),
    Cache.AgreesWith (fun page => s.tlbs c (asid, page)) (s.tables asid)

def System.translateCore {nCores : Nat} (s : System nCores) (c : Fin nCores)
    (bits : Nat) (access : Access) (address : Nat) : System nCores :=
  let asid := s.running c
  let next := (translate (s.tables asid) (s.slice c) bits access address).2
  let tlb : Tlb := fun key => if key.1 = asid then next key.2 else s.tlbs c key
  { s with tlbs := Function.update s.tlbs c tlb }

def Shootdown {nCores : Nat} (s s' : System nCores) (asid : Asid) (page : Nat) : Prop :=
  (∀ a, a ≠ asid → s'.tables a = s.tables a) ∧
  (s'.tables asid).base = (s.tables asid).base ∧
  (s'.tables asid).entryBytes = (s.tables asid).entryBytes ∧
  (∀ addr, addr ≠ (s.tables asid).entryAddress page →
    (s'.tables asid).entryAt addr = (s.tables asid).entryAt addr) ∧
  (∀ c key, key ≠ (asid, page) → s'.tlbs c key = s.tlbs c key) ∧
  (∀ c, s'.tlbs c (asid, page) = none) ∧
  s'.running = s.running

def ContextSwitch {nCores : Nat} (s s' : System nCores) (c : Fin nCores)
    (asid : Asid) : Prop :=
  s'.tables = s.tables ∧
  s'.running = Function.update s.running c asid ∧
  (∀ c', c' ≠ c → s'.tlbs c' = s.tlbs c') ∧
  (s'.tlbs c = (fun _ => none) ∨ s'.tlbs c = s.tlbs c)

inductive Step {nCores : Nat} (bits : Nat) : System nCores → System nCores → Prop where
  | translateStep (c : Fin nCores) (access : Access) (address : Nat) (s : System nCores) :
      Step bits s (s.translateCore c bits access address)
  | shootdownStep (s s' : System nCores) (asid : Asid) (page : Nat) :
      Shootdown s s' asid page → Step bits s s'
  | switchStep (s s' : System nCores) (c : Fin nCores) (asid : Asid) :
      ContextSwitch s s' c asid → Step bits s s'

inductive Reachable {nCores : Nat} (bits : Nat) : System nCores → Prop where
  | initial (s : System nCores) : (∀ c, s.tlbs c = fun _ => none) → Reachable bits s
  | step (s s' : System nCores) : Reachable bits s → Step bits s s' → Reachable bits s'

/-- **Consistency of translation lookaside buffers under shootdown.** On a machine with
`nCores` cores, `bits` offset bits, one page table per address-space identifier and one
tagged TLB per core, every state reachable from empty TLBs by translation, shootdown and
context-switch steps satisfies `Agrees`: every cached entry on every core equals the mapping
of its own page-table entry, which is valid and present. Hence every translation served
from a TLB equals the walk of the running address space's page table: `translate` returns
`Except.map` of `walk` with the translated address. Translation with TLBs refines
translation by the page table.

Source: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy
Pieces*, v1.10, Chapter 19, `https://pages.cs.wisc.edu/~remzi/OSTEP/vm-tlbs.pdf` (the TLB as
a cache of translations, miss handling, and §19.5 context switches). The invariant and its
proof are written out on the ATLAS page. -/
public theorem_wanted tlb_shootdown_consistency {nCores bits : Nat} {s : System nCores}
    (hreach : Reachable bits s) :
    s.Agrees ∧
      ∀ (c : Fin nCores) (access : Access) (address : Nat),
        (translate (s.tables (s.running c)) (s.slice c) bits access address).1 =
          Except.map (fun m : Mapping => m.frame * pageSize bits + offset bits address)
            (walk (s.tables (s.running c)) access (vpn bits address))

end Cslib.Semantics.PagedAddressTranslation
