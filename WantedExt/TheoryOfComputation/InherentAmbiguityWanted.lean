/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.InherentAmbiguity

@[expose] public section

set_option autoImplicit false

namespace Cslib.InherentAmbiguityWanted

/-- **Inherent ambiguity of $\{a^i b^j c^k : i = j \text{ or } j = k\}$.**
Over the three-letter alphabet $\{a, b, c\}$, let

$$L = \{\, a^i b^j c^k : i, j, k \in \mathbb{N},\ i = j \text{ or } j = k \,\}.$$

The following holds: every context-free grammar $g$ over $\{a, b, c\}$ with $L(g) = L$ is ambiguous,
that is, some word of $L$ has two different leftmost derivations in $g$.

Sources:
- S. Ginsburg, *The Mathematical Theory of Context-Free Languages*, McGraw-Hill, 1966.
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, p. 108 and Problem
  2.29.

Source: S. Ginsburg, The Mathematical Theory of Context-Free Languages, McGraw-Hill, 1966;
J. E. Hopcroft and J. D. Ullman, Introduction to Automata Theory, Languages, and
Computation, Addison-Wesley, 1979, Chapter 7. -/
theorem_wanted inherently_ambiguous_example :
  ∀ g : ContextFreeGrammar (Fin 3), g.language =
    Cslib.Language.inherentlyAmbiguousLang → Cslib.Language.IsAmbiguous g

end Cslib.InherentAmbiguityWanted
