# Sheaf of linear differential operators $\mathcal{D}_X$ and order filtration

On a smooth complex algebraic variety (or complex manifold) $X$ of dimension $n \ge 1$, the sheaf $\mathcal{D}_X$ of linear differential operators is a filtered sheaf of noncommutative $\mathbb{C}$-algebras whose associated graded sheaf is the commutative polynomial algebra on the cotangent bundle $T^*X$.

Define the order filtration $F_k \mathcal{D}_X \subseteq \mathcal{E}nd_{\mathbb{C}}(\mathcal{O}_X)$ inductively for $k \in \mathbb{Z}$ by $F_k \mathcal{D}_X = 0$ for $k < 0$, $F_0 \mathcal{D}_X = \mathcal{O}_X$ (acting by multiplication), and for $k \ge 1$,

$$
F_k \mathcal{D}_X = \{P \in \mathcal{E}nd_{\mathbb{C}}(\mathcal{O}_X) : [P, f] \in F_{k-1} \mathcal{D}_X \text{ for all } f \in \mathcal{O}_X\},
$$

and set $\mathcal{D}_X = \bigcup_{k \ge 0} F_k \mathcal{D}_X$. In local coordinates $(x_1, \dots, x_n)$, sections of $F_k \mathcal{D}_X$ are unique sums $\sum_{|\alpha| \le k} a_\alpha(x) \partial_x^\alpha$ with $a_\alpha \in \mathcal{O}_X$.

The associated graded sheaf is a commutative sheaf of graded $\mathcal{O}_X$-algebras,

$$
\operatorname{gr}^F \mathcal{D}_X = \bigoplus_{k \ge 0} F_k \mathcal{D}_X / F_{k-1} \mathcal{D}_X \cong \operatorname{Sym}_{\mathcal{O}_X}(\Theta_X) \cong \pi_* \mathcal{O}_{T^*X}^{\mathrm{pol}},
$$

identifying it with regular functions on $T^*X$ polynomial along the fibers. For $P \in F_k \mathcal{D}_X$ and $Q \in F_l \mathcal{D}_X$, the commutator $[P, Q] \in F_{k+l-1} \mathcal{D}_X$ has principal symbol equal to the canonical symplectic Poisson bracket $\{\sigma_k(P), \sigma_l(Q)\}$ on $T^*X$.

## Depends on

- [Is Complex Variety](../../constructible-complexes-and-rational-perverse-sh/is-complex-variety.md)
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../../../Analysis/operator-theory/fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Is Complex Variety](../../constructible-complexes-and-rational-perverse-sh/is-complex-variety.md)
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../../../Analysis/operator-theory/fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Sources

- Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*, Progress in Mathematics 236, Birkhäuser, 2008, Sections 1.1 and 2.1, [DOI: 10.1007/978-0-8176-4523-6](https://doi.org/10.1007/978-0-8176-4523-6).
- Masaki Kashiwara, *D-Modules and Microlocal Calculus*, Translations of Mathematical Monographs 217, American Mathematical Society, 2003, Chapter 1, [DOI: 10.1090/mmono/217](https://doi.org/10.1090/mmono/217).
