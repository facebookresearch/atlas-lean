/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreePriceReservePopulationAlias
import Mathlib.Tactic

-- Enumerate the actual bids at every auction profile. Keep the top two bids seen,
-- rather than using the single-exceedance formula in the production statement.
private def cash (q : ℕ) (l : List ℕ) :=
  let t : ℕ × ℕ := l.foldl (fun z a =>
    (max z.1 a,max z.2 (min z.1 a))) (0,0)
  if q≤t.1 then max q t.2 else 0
private def total (q : ℕ) (n : ℕ) := ((List.replicate n [(0:ℕ),2,4]).foldr
  (fun row z => row.flatMap fun v => z.map (v::·)) [[]]).map (cash q) |>.sum

example : total 0 2=10 ∧ total 2 2=18 ∧ total 4 2=20 ∧ total 3 2=16 ∧
    total 0 4=210 ∧ total 2 4=226 ∧ total 4 4=260 ∧ total 3 4=228 := by decide

-- Near the b=1/4 alias, both catalogues have exactly 10^24 profile tickets.
-- Check actual payment totals, not formula values, using rational approximations
-- of the two cutoffs accurate to six decimal places. Prices here are in half ticks.
private def hist : ℕ → List (ℕ × ℕ) → List (List ℕ × ℕ)
  | 0,_ => [([],1)]
  | n+1,w => w.flatMap fun (a,m) => (hist n w).map fun (l,v) => (a::l,m*v)
private def paid (n : ℕ) (w : List (ℕ × ℕ)) (q : ℕ) :=
  ((hist n w).map fun (l,v) => v*cash q l).sum
private def leftBook := [(0,24014*10^6),(2,957382^2-24014*10^6),(4,10^12-957382^2)]
private def rightBook := [(0,250000),(2,707382),(4,42618)]

example : ([0,1,2,4]:List ℕ).all (fun q =>
    let x := paid 2 leftBook q; let y := paid 4 rightBook q; decide (x-y+(y-x)<10^18))=true ∧
    paid 2 leftBook 3+3*10^21<paid 4 rightBook 3 := by decide
