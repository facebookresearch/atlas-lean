# Goerss–Hopkins–Miller realization of Morava E-theory

The assignment sending a perfect field $k$ of characteristic $p$ and a formal group $\Gamma$ of finite height $n \ge 1$ over $k$ to its Lubin–Tate Morava $E$-theory spectrum $E(k, \Gamma)$ lifts essentially uniquely to a functor into $E_\infty$-ring spectra. In particular, the extended Morava stabilizer group $\mathbb{G}_n$ acts on $E_n$ by $E_\infty$-ring automorphisms.

Let $\mathcal{FGL}_p$ be the groupoid whose objects are pairs $(k, \Gamma)$ consisting of a perfect field $k$ of characteristic $p$ and a one-dimensional commutative formal group $\Gamma$ of finite height $n \ge 1$ over $k$, and whose morphisms $(k, \Gamma) \to (k', \Gamma')$ are pairs consisting of a field homomorphism $i \colon k \to k'$ and an isomorphism $i^* \Gamma \xrightarrow{\sim} \Gamma'$. There is a functor from $\mathcal{FGL}_p$ to the $\infty$-category $\mathrm{CAlg}(\mathrm{Sp})$ of commutative ($E_\infty$) ring spectra sending $(k, \Gamma)$ to the Landweber-exact Lubin–Tate spectrum $E(k, \Gamma)$ with coefficients

$$
\pi_* E(k, \Gamma) \cong W(k)[[u_1, \dots, u_{n-1}]][u^{\pm 1}], \qquad |u| = -2,
$$

such that for all objects $(k, \Gamma)$ and $(k', \Gamma')$ of $\mathcal{FGL}_p$, the mapping space of $E_\infty$-ring maps is discrete with

$$
\pi_0 \operatorname{Map}_{\mathrm{CAlg}(\mathrm{Sp})}\bigl(E(k, \Gamma), E(k', \Gamma')\bigr) \cong \operatorname{Hom}_{\mathcal{FGL}_p}\bigl((k, \Gamma), (k', \Gamma')\bigr),
$$

and $\pi_m \operatorname{Map}_{\mathrm{CAlg}(\mathrm{Sp})}(E(k, \Gamma), E(k', \Gamma')) = 0$ for all $m \ge 1$. Specializing to $(\mathbb{F}_{p^n}, \Gamma_n)$ endows $E_n$ with a canonical coherent action of the extended Morava stabilizer group $\mathbb{G}_n$ through $E_\infty$-ring automorphisms.

## Expansion

Break the Goerss–Hopkins obstruction-theory proof into: (1) construction of the Goerss–Hopkins obstruction theory for $E_\infty$-ring maps and realizations via André–Quillen cohomology of $E_*(E)$-algebras (in the category of $\Theta$-algebras / Dyer–Lashof operations); (2) proof that the completed cooperation algebra $\pi_* L_{K(n)}(E_n \wedge E_n) \cong \operatorname{Map}_c(\mathbb{G}_n, E_{n,*})$ is ind-étale (pro-étale) over $E_{n,*}$, causing all André–Quillen obstruction groups $H_{\mathrm{AQ}}^s$ ($s \ge 1$) to vanish; and (3) assembly of the discrete mapping-space equivalence and functoriality on $\mathcal{FGL}_p$.

## Depends on

- [Morava E-theory](../morava-e-theory.md)
- [Morava stabilizer group](morava-stabilizer-group.md)
- [Ring spectra](../../stable-homotopy-theory/ring-spectra.md)
- [Landweber exact functor theorem](../../complex-oriented-cohomology/landweber-exactness.md)

## Proof depends on

- [Morava E-theory](../morava-e-theory.md)
- [Morava stabilizer group](morava-stabilizer-group.md)
- [Ring spectra](../../stable-homotopy-theory/ring-spectra.md)
- [Landweber exact functor theorem](../../complex-oriented-cohomology/landweber-exactness.md)

## Sources

- P. G. Goerss and M. J. Hopkins, [“Moduli spaces of commutative ring spectra”](https://doi.org/10.1017/CBO9780511529955.009), in *Structured Ring Spectra*, LMS Lecture Note Series **315**, Cambridge University Press, 2004, Section 7, Corollaries 7.6 and 7.7.
- C. Rezk, [“Notes on the Hopkins–Miller theorem”](https://doi.org/10.1090/conm/220/03095), in *Homotopy Theory via Algebraic Geometry and Group Representations*, Contemporary Mathematics **220**, AMS, 1998, 313–366.
