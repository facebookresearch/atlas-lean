# Norm bounds and dense-set tests for strong and weak operator convergence

Let $(T_n)_{n\in\mathbb N}$ be a sequence of bounded linear operators on a separable complex Hilbert space $H$, and let $T$ be a bounded linear operator on $H$. Strong operator convergence to $T$ tests $T_nx\to Tx$ in norm for each $x\in H$. Weak operator convergence to $T$ tests the scalar limits $\langle y,T_nx\rangle\to\langle y,Tx\rangle$ for each $x,y\in H$, with the inner product linear in its second argument.

1. If $T_n$ converges to $T$ in either the strong or the weak operator topology, then for every real $a<\|T\|$ there is an index $N$ such that $\|T_n\|>a$ for all $n\ge N$, where the norms are operator norms.
2. The operator norms $\|T_n\|$ are bounded by a common constant if $(T_nx)_n$ is norm Cauchy for every $x\in H$. They are also bounded by a common constant if $(\langle y,T_nx\rangle)_n$ is Cauchy in $\mathbb C$ for every $x,y\in H$.
3. Suppose the operator norms $\|T_n\|$ are uniformly bounded, and let $D$ be a norm-dense subset of $H$. If $T_nx\to Tx$ in norm for every $x\in D$, then $T_n$ converges strongly to $T$. If $\langle y,T_nx\rangle\to\langle y,Tx\rangle$ for every $x\in D$ and every $y\in H$, then $T_n$ converges weakly to $T$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [Strong operator convergence characterized by weak operator convergence](../tendsto-apply-iff-tendsto-inner-and-tend.md): the pointwise and inner-product tests for the two topologies.
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md): the metric Cauchy condition for the vector and scalar sequences.
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](uniform-boundedness-principle.md)
- [Weakly bounded sets of operators are bounded](exists-bound-op-norm-of-forall-inner-bou.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality in the dense-set estimate.

## Expansion

- Prove that every bounded linear operator $T$ on $H$ satisfies $\|T\| = \sup_{\|x\| = \|y\| = 1} |\langle y, T x \rangle|$ (Teschl, 2014, Section 2.2, p. 66, (2.14)).
- Prove that every weak Cauchy sequence $(x_n)$ in $H$ is norm-bounded (Teschl, 2014, Section 1.6, p. 56, Lemma 1.12(ii)).
- Prove that for every unit vector $x \in H$ with $T_n x \to T x$ in norm, $\|T x\| = \lim_{n \to \infty} \|T_n x\| \le \liminf_{n \to \infty} \|T_n\|$ (Teschl, 2014, Section 1.6, p. 57, proof of Lemma 1.14(i)).
- Prove that for every pair of unit vectors $x, y \in H$ with $\langle y, T_n x \rangle \to \langle y, T x \rangle$, $|\langle y, T x \rangle| = \lim_{n \to \infty} |\langle y, T_n x \rangle| \le \liminf_{n \to \infty} \|T_n\|$ (stated without proof in Teschl, 2014, Section 1.6, pp. 57–58, proof of Lemma 1.14).
- Prove that if $\sup_n \|T_n\| \le C$ and $\|T\| \le C$, then for all $x, z \in H$, $\|T_n x - T x\| \le 2 C \|x - z\| + \|T_n z - T z\|$ (Teschl, 2014, Section 1.6, p. 58, proof of Lemma 1.14(iii)).
- Prove that if $\sup_n \|T_n\| \le C$ and $\|T\| \le C$, then for all $x, y, z \in H$, $|\langle y, (T_n - T) x \rangle| \le 2 C \|y\| \|x - z\| + |\langle y, (T_n - T) z \rangle|$ (stated without proof in Teschl, 2014, Section 1.6, pp. 57–58, proof of Lemma 1.14).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, 2014, §1.6, Lemma 1.14(i)–(iii) and its weak version, pp. 57–58. For the conventions, see §1.1, p. 43 (inner product), §1.2, p. 48 (separability), and §1.6, (1.49)–(1.51), pp. 55–57. The proof refers to the argument of Lemma 1.12(ii), p. 56, and to §2.2, (2.14), p. 66.

## Related topics

- [Weakly bounded sets of operators are bounded](exists-bound-op-norm-of-forall-inner-bou.md)
