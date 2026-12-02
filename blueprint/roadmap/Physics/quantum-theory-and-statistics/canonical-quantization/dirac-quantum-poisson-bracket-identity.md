# Dirac's identity for quantum Poisson brackets

A bracket on a noncommutative ring that obeys the Leibniz rule in each argument is tied to the commutator: the bracket of one pair times the commutator of a second pair equals the commutator of the first pair times the bracket of the second.

**Lemma.** Let $A$ be an associative algebra with identity over a commutative ring, and let $B : A \times A \to A$ be a bilinear map such that for all $x, y, z \in A$

$$
B(xy, z) = B(x, z)\, y + x\, B(y, z), \qquad B(x, yz) = B(x, y)\, z + y\, B(x, z) .
$$

Then for all $u_1, v_1, u_2, v_2 \in A$

$$
B(u_1, v_1)\,(u_2 v_2 - v_2 u_2) = (u_1 v_1 - v_1 u_1)\, B(u_2, v_2) .
$$

Antisymmetry and the Jacobi identity are not assumed. If $A$ is commutative both sides vanish and the lemma says nothing. Historically the identity is attributed to Dirac's derivation of the quantum Poisson bracket, after which the bracket is taken proportional to the commutator, $uv - vu = i\hbar\, B(u, v)$; that step needs a hypothesis on $A$, and for full matrix algebras it is [the classification of biderivations](biderivations-of-a-full-matrix-algebra.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

Expand $B(u_1 u_2, v_1 v_2)$ in two ways. Applying the first rule and then the second gives

$$
\big(B(u_1, v_1) v_2 + v_1 B(u_1, v_2)\big) u_2 + u_1 \big(B(u_2, v_1) v_2 + v_1 B(u_2, v_2)\big),
$$

and applying the second rule and then the first gives

$$
\big(B(u_1, v_1) u_2 + u_1 B(u_2, v_1)\big) v_2 + v_1 \big(B(u_1, v_2) u_2 + u_1 B(u_2, v_2)\big).
$$

The terms $v_1 B(u_1, v_2) u_2$ and $u_1 B(u_2, v_1) v_2$ occur in both; cancelling them in the additive group of $A$ leaves the identity.

## Sources

Support (read for this page):

- C. Martín González, J. Repka and J. Sánchez-Ortega, "Automorphisms, σ-biderivations and σ-commuting maps of triangular algebras", [arXiv:1312.3980v2](https://arxiv.org/abs/1312.3980v2), Lemma 5.11(i) with $\sigma$ the identity: $D(x, y)[u, v] = [x, y]D(u, v)$ for every biderivation $D$ of an algebra, credited there to Brešar and Benković.

Attribution (originals were not consulted; cited for attribution only):

- P. A. M. Dirac, "The fundamental equations of quantum mechanics", *Proceedings of the Royal Society of London A* 109 (1925), 642–653, [doi:10.1098/rspa.1925.0150](https://doi.org/10.1098/rspa.1925.0150)
- M. Brešar, "On generalized biderivations and related maps", *Journal of Algebra* 172 (1995), 764–786, [doi:10.1006/jabr.1995.1069](https://doi.org/10.1006/jabr.1995.1069)

Scope: the statement is the bilinear form of the support's lemma; the historical link to Dirac's bracket is attribution, unverified against the original text.
