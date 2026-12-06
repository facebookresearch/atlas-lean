# Theorems of K with extra axioms

Let $\Lambda$ be a set of modal formulas, the extra axioms. The theorems of
$\mathbf{K} \oplus \Lambda$, the Hilbert system of K with the extra axioms $\Lambda$, form the least
set of modal formulas that contains, for all modal formulas $\varphi$, $\psi$, $\chi$, the
propositional axioms
$\varphi \to (\psi \to \varphi)$,
$(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$ and
$\neg\neg\varphi \to \varphi$ (where $\neg\varphi$ is $\varphi \to \bot$) and the distribution
axiom $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$, that contains every member of
$\Lambda$, and that is closed under modus ponens (from $\varphi \to \psi$ and $\varphi$ infer
$\psi$) and necessitation (from $\varphi$ infer $\Box\varphi$).

## Remarks

The members of $\Lambda$ are fixed axioms, not schemes: there is no rule of uniform substitution,
so a substitution instance of a member of $\Lambda$ need not be a theorem. For example, let
$\Lambda = \{p\}$ for an atom $p$ and let $q$ be a different atom. Then $p$ is a theorem but $q$
is not: in the one-world model in which $p$ is true and $q$ is false, every member of $\Lambda$ is
valid, so every theorem holds there by [soundness](valid.md), while $q$ fails.

The theorems of $\mathbf{K} \oplus \Lambda$ are closed under uniform substitution exactly when every
substitution instance of a member of $\Lambda$ is a theorem; they are then the closure of the axioms
above and $\Lambda$ under modus ponens, necessitation and uniform substitution, which in the usual
presentation is the smallest normal modal logic containing $\Lambda$. This holds in particular when
$\Lambda$ is closed under uniform substitution, as for the axiom schemes of T, S4, S5, K4 and GL.
That closure is sufficient but not necessary: if, for instance, every member of $\Lambda$ is
already a theorem of K, the theorems are those of K, which are closed under uniform substitution.

For the closure criterion, induct on a derivation: uniform substitution preserves each logical axiom schema, modus ponens and necessitation. The only remaining case is the additional-axiom rule. Conversely, every additional axiom is itself a theorem.

## Sources

- [`Cslib.Modal.Derivable`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L76-L84); the [module convention](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L27-L32) distinguishes fixed axioms from schemes.
