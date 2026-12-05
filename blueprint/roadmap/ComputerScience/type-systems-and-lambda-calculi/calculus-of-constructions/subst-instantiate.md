# Substitution lemma

Substituting $\sigma$ into $b[x := a]$ is instantiating the
substitution of the lifted $\sigma$ into $b$ with the substitution of $\sigma$ into $a$. This is
the de Bruijn form of the substitution lemma $M[x := N][y := L] \equiv M[y := L][x := N[y := L]]$
for $x \not\equiv y$ and $x \notin \mathrm{FV}(L)$ (Barendregt, *Lambda calculi with types*,
Proposition 2.1.6).
