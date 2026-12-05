# Binding of Pedersen vector commitments from discrete logarithm

Multi-generator Pedersen vector commitments over a prime-order group are computationally binding under the discrete logarithm assumption, with a tight reduction to finding a nontrivial discrete-log relation.

Let $\mathbb{G}$ be a cyclic group of prime order $p$ and let $n \ge 1$. Sample $n + 1$ independent uniform generators $(g_1, \dots, g_n, h) \leftarrow (\mathbb{G} \setminus \{1\})^{n+1}$. The *Pedersen vector commitment* to $\vec{a} = (a_1, \dots, a_n) \in \mathbb{F}_p^n$ with blinding factor $r \in \mathbb{F}_p$ is

$$
\mathsf{Com}(\vec{a}; r) = h^r \prod_{i=1}^n g_i^{a_i} \in \mathbb{G}.
$$

**Lemma.** Any probabilistic polynomial-time adversary that outputs two distinct openings $(\vec{a}, r) \ne (\vec{a}', r')$ with $\mathsf{Com}(\vec{a}; r) = \mathsf{Com}(\vec{a}'; r')$ finds a nontrivial discrete-logarithm relation among $(g_1, \dots, g_n, h)$, and yields a discrete-logarithm solver in $\mathbb{G}$ with advantage at least $(1 - 1/p)$ times its binding-break probability.

## Proof sketch

Given a discrete-logarithm challenge $(g, Y = g^x)$, embed $(g, Y)$ into the generator vector by setting $g_i = g^{\alpha_i} Y^{\beta_i}$ for $1 \le i \le n$ and $h = g^{\alpha_0} Y^{\beta_0}$ with independent uniform $(\alpha_i, \beta_i) \in \mathbb{F}_p^2$ (resampling if any generator equals $1$). Conditioned on the generator tuple $(g_1, \dots, g_n, h)$, the vector $(\beta_0, \dots, \beta_n)$ is uniformly distributed on $\mathbb{F}_p^{n+1}$ independently of the adversary's view. A binding collision yields a nonzero difference $\Delta = (r - r', a_1 - a_1', \dots, a_n - a_n') \ne 0$ satisfying

$$
g^{\langle \Delta, \vec{\alpha} \rangle} Y^{\langle \Delta, \vec{\beta} \rangle} = 1.
$$

Since $\Delta \ne 0$, $\langle \Delta, \vec{\beta} \rangle \ne 0$ holds with probability $1 - 1/p$, yielding

$$
x = -\frac{\langle \Delta, \vec{\alpha} \rangle}{\langle \Delta, \vec{\beta} \rangle} \bmod p.
$$

## Depends on

- [Pedersen commitment value](../../../commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/commit-value.md)
- [Discrete-logarithm advantage](../../../../public-key/hardness-assumptions/dlog-advantage.md)

## Proof depends on

- [Pedersen commitment value](../../../commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/commit-value.md)
- [Computational binding of Pedersen commitments from the discrete logarithm](../../../commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/binding-advantage-le.md)
- [Discrete-logarithm advantage](../../../../public-key/hardness-assumptions/dlog-advantage.md)

## Sources

- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, "Efficient Zero-Knowledge Arguments for Arithmetic Circuits in the Discrete Log Setting", *EUROCRYPT 2016*, LNCS 9666, Section 2 ([DOI 10.1007/978-3-662-49896-5_12](https://doi.org/10.1007/978-3-662-49896-5_12)).
- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, "Bulletproofs: Short Proofs for Confidential Transactions and More", *IEEE Symposium on Security and Privacy 2018*, Section 2 ([DOI 10.1109/sp.2018.00020](https://doi.org/10.1109/sp.2018.00020)).
