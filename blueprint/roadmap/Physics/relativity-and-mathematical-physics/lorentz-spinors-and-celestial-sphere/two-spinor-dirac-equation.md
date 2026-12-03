# Two-spinor form of the Dirac equation

**Theorem.** If two-component spinor fields satisfy $\nabla^{AA'} \alpha_A = \mu \beta^{A'}$ and $\nabla_{AA'} \beta^{A'} = -\mu \alpha_A$ in flat spacetime, then each component satisfies the Klein–Gordon equation with mass $m = \sqrt 2\, \mu$: a massive Dirac field is a pair of two-component fields of opposite chirality coupled by the mass.

Setting. Minkowski space with signature $(+, -, -, -)$; $\nabla_{AA'}$ is the spinor form of the coordinate derivative $\partial_a$, normalized so that

$$
\nabla_{AA'} \nabla^{BA'} = \tfrac12\, \delta_A{}^B\, \square, \qquad \nabla^{AB'} \nabla_{AA'} = \tfrac12\, \delta_{A'}{}^{B'}\, \square, \qquad \square = \nabla_a \nabla^a = \partial_t^2 - \Delta .
$$

Let $\mu > 0$ and let $\alpha_A$, $\beta^{A'}$ be spinor fields of class $C^2$ with

$$
\nabla^{AA'} \alpha_A = \mu\, \beta^{A'}, \qquad \nabla_{AA'} \beta^{A'} = -\mu\, \alpha_A .
$$

Then $(\square + 2\mu^2)\, \alpha_A = 0$ and $(\square + 2\mu^2)\, \beta^{A'} = 0$, so with $\mu = m/\sqrt 2$ both satisfy $(\square + m^2) \phi = 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

With $\mu = 0$ the same system decouples into the two massless Weyl equations of helicity $\mp \tfrac12$. Apply $\nabla_{BA'}$ to the first equation: $\nabla_{BA'} \nabla^{AA'} \alpha_A = \mu \nabla_{BA'} \beta^{A'} = -\mu^2 \alpha_B$, and the left side is $\tfrac12 \square \alpha_B$. Apply $\nabla^{AB'}$ to the second equation: $\tfrac12 \square \beta^{B'} = -\mu \nabla^{AB'} \alpha_A = -\mu^2 \beta^{B'}$. The four-component spinor $(\alpha_A, \beta^{A'})$ in a chiral basis satisfies Dirac's equation $i \gamma^a \partial_a \psi = m \psi$ for suitable gamma matrices; the sign and factor conventions of that identification vary between sources, which is why this page states the two-spinor system with its own normalization. For $\mu\ne0$ these are coupled equations, not two independent massless equations. Penrose's "zigzag" picture is a heuristic reading of this system: the two chiral parts are pictured as massless particles of opposite helicity, each converting into the other at a rate set by $\mu$.

## Sources

- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*, Cambridge University Press, 1984, Chapter 4 (two-spinor form of the Dirac equation). https://doi.org/10.1017/CBO9780511564048
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge University Press, 1986. https://doi.org/10.1017/CBO9780511524486
- H. K. Dreiner, H. E. Haber and S. P. Martin, "Two-component spinor techniques and Feynman rules for quantum field theory and supersymmetry", Physics Reports 494 (2010), 1–196; arXiv:0812.1594v6, Section 3.2, eq. (3.2.18) (a Dirac fermion as two two-component fields coupled by the mass), and Section 3.1, the identities after eq. (3.1.12) (the mass shell $p^2 = m^2$). Their sigma-matrix derivative carries no factor $1/\sqrt 2$, so their $m$ corresponds to $\sqrt 2\, \mu$ here, up to phase and sign conventions. https://doi.org/10.1016/j.physrep.2010.05.002
