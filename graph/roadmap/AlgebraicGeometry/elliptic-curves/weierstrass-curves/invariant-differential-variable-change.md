# The invariant differential under a variable change

Let $F$ be a field, $W$ a Weierstrass
curve over $F$ with $\Delta_W \ne 0$, $C = (u, r, s, t)$ a variable change and $W' = C \cdot W$,
and let $A_W = F[x, y]/(f_W)$ and $A_{W'} = F[x, y]/(f_{W'})$. Then:

1. the $F$-algebra homomorphism $\varphi : F[x, y] \to F[x, y]$ with
   $\varphi(x) = u^2 x + r$ and $\varphi(y) = u^3 y + u^2 s x + t$ induces an isomorphism
   $\bar\varphi : A_W \to A_{W'}$ (`WeierstrassCurve.variableChangeEquiv`), with
   $\bar\varphi(\bar g) = \overline{\varphi(g)}$;
2. the map $\varphi_* : \Omega^1_{A_W/F} \to \Omega^1_{A_{W'}/F}$ with
   $\varphi_*(a \, db) = \bar\varphi(a) \, d\bar\varphi(b)$ (`WeierstrassCurve.kaehlerMapAlgHom`)
   sends $\omega_W$ to $u^{-1} \omega_{W'}$, where $\omega_W$ and $\omega_{W'}$ are the invariant
   differentials (`WeierstrassCurve.invariantDifferential`).

## Sources

- B. Conrad, "Minimal models for elliptic curves", notes, version of 21 November 2015, p. 6 ("the standard transformation laws for discriminants and invariant differentials"); J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021, Chapter II, Theorem 2.4(b), p. 52, for the variable change and the coefficients of $W'$. The transformation law is proved here.
