/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Bounded-error probabilistic polynomial time is contained in exponential time.** Every
binary language decided in polynomial time with independent fair random bits and error at
most $1/3$ on each input is decidable deterministically in time $2^{n^{O(1)}}$, where $n$ is
the input length. This declaration requests the inclusion; it does not prove a machine simulation.

Source: B. Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. S. Arora and B. Barak, *Computational
Complexity: A Modern Approach*, 8 January 2007 draft, §7.1, p. 117, after Remark 7.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>, gives the inclusion by enumerating every
random tape and computing the acceptance probability exactly. -/
public theorem_wanted bpp_subset_exp : BPP ⊆ EXP

end Cslib.Complexity.Classes
