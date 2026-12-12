# Negation of Erdős Problem 707, weak form, as a statement

It is not the case that every finite Sidon set
$A \subseteq \mathbb{N}$ is contained in a perfect difference set modulo $m^2 + m + 1$ for some
natural number $m \ge 1$: there is a finite Sidon set $A \subseteq \mathbb{N}$ such that for every
$m \ge 1$, no set $B \subseteq \mathbb{N}$ with $A \subseteq B$ is a perfect difference set modulo
$m^2 + m + 1$. Here $A$ is Sidon when $w + x = y + z$ with $w, x, y, z \in A$ forces
$\{w, x\} = \{y, z\}$, and $B$ is a perfect difference set modulo $v$ when every nonzero residue
$r$ modulo $v$ satisfies $r \equiv a - b \pmod{v}$ for exactly one ordered pair $(a, b)$ of
elements of $B$.

The abstract of B. Alexeev and D. G. Mixon's paper states: "… Paul Erdős repeatedly posed one of his
“favorite” conjectures: every finite Sidon set can be extended to a finite perfect difference set.
We establish that {1, 2, 4, 8, 13} is a counterexample to this conjecture." erdosproblems.com/707
adds: "Hall proved that $\{1,3,9,10,13\}$ cannot be extended to any perfect difference set."

As of 7 December 2026, the Lean statement `sidonExtendsToPerfectDifferenceSet_refuted` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). Its refereed source is B. Alexeev and D. G. Mixon, Proc.
Natl. Acad. Sci. U.S.A. 123(21) (2026), https://doi.org/10.1073/pnas.2531760123, in the form of its
Theorem 9 (numbering of arXiv:2510.19804v2): "The finite Sidon set $\{1,2,4,8,13\}$, which is the
first *five* terms of the Mian–Chowla sequence, does not extend to a finite perfect difference set
modulo any $v>0$."

## Sources

- B. Alexeev and D. G. Mixon, Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof, Proc. Natl. Acad. Sci. U.S.A. 123(21) (2026), https://doi.org/10.1073/pnas.2531760123 (abstract); T. F. Bloom, Erdős Problems, Problem #707, https://www.erdosproblems.com/707 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 13287–13291, informal status "disproved", last update 2025-10-21); M. Hall, Jr., Cyclic projective planes, Duke Math. J. 14 (1947), 1079–1090.
