# Upper ramification groups through a common generator

Let $B \to B'$ be a map of discrete valuation rings with $v_{B'}(b) = v_B(b)$ for $b \in B$, let finite groups $G$ and $G'$ act on $B$ and $B'$ by ring automorphisms, and let $\rho \colon G' \to G$ be an isomorphism with $\sigma(b) = \rho(\sigma)(b)$ for $\sigma \in G'$ and $b \in B$. Let $x \in B$ generate $B$ as an algebra over a ring $A$ whose image $G$ fixes, and generate $B'$ as an algebra over a ring $A'$ whose image $G'$ fixes. Then the Herbrand functions at the maximal ideals agree, $\varphi_{G'} = \varphi_G$, and for every real $v$

$$\rho(G'^{\,v}) = G^v.$$

On the way, for any surjective homomorphism $\rho \colon G' \to G$ with $G'_i = \rho^{-1}(G_i)$ for every integer $i$, the relative indices $(G'_0 : G'_t)$ and $(G_0 : G_t)$ agree, so the Herbrand functions and their inverses agree (`Ideal.herbrandFunction_eq_of_ramificationGroup_eq_comap`, `Ideal.herbrandPsi_eq_of_ramificationGroup_eq_comap`), and for finite groups $G'^{\,v} = \rho^{-1}(G^v)$ (`Ideal.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap`).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, Lemma 1.84 and its proof, p. 33 ("the ramification groups coincide", used for the upper numbering in
  Proposition 1.85); §1.3.3, p. 26, the function $\Phi = \varphi_{L/K}$ (1.39) and the upper numbering $G^v = G_{\psi(v)}$.
