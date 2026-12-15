# Logarithmic differential forms along a normal crossing divisor

Let $X$ be a nonsingular variety of dimension $n$ over an algebraically closed field $k$, let $D =
\sum_{j=1}^r D_j$ be a reduced normal crossing divisor on $X$, with nonsingular components $D_j$
meeting transversally, and let $\tau \colon U = X \setminus D \to X$ be the inclusion. Write
$\Omega^a_X(*D) = \varinjlim_\nu \Omega^a_X(\nu D) = \tau_* \Omega^a_U$ for the sheaf of algebraic
$a$-forms with poles along $D$; with the exterior derivative $d$ it is a complex.

The sheaf $\Omega^a_X(\log D)$ of **$a$-forms with logarithmic poles along $D$** is the subsheaf of
$\Omega^a_X(*D)$ whose sections over an open set $V \subseteq X$ are the $\alpha \in \Gamma(V,
\Omega^a_X(*D))$ such that both $\alpha$ and $d\alpha$ have at most simple poles along $D$. Then:

1. $(\Omega^\bullet_X(\log D), d)$ is a subcomplex of $(\Omega^\bullet_X(*D), d)$, and
   $\Omega^a_X(\log D) = \bigwedge^a \Omega^1_X(\log D)$.
2. $\Omega^a_X(\log D)$ is locally free. More precisely, let $p \in X$ lie on $D_1, \dots, D_s$ and
   on no other component, and choose local parameters $f_1, \dots, f_n$ at $p$ such that $D_j$ is
   defined by $f_j = 0$ for $j \le s$. Put $\delta_j = df_j / f_j$ for $j \le s$ and $\delta_j =
   df_j$ for $j > s$, and $\delta_I = \delta_{j_1} \wedge \dots \wedge \delta_{j_a}$ for $I = \{j_1
   < \dots < j_a\} \subseteq \{1, \dots, n\}$. Then the $\delta_I$ with $|I| = a$ form a basis of
   $\Omega^a_X(\log D)$ near $p$.
3. In this local frame, the **residue map** $\Omega^1_X(\log D) \to \bigoplus_j \mathcal{O}_{D_j}$
   sends $\sum_j a_j \delta_j$ to $(a_j|_{D_j})_{j \le s}$; the map $\beta_1 \colon \Omega^a_X(\log D)
   \to \Omega^{a-1}_{D_1}(\log (D - D_1)|_{D_1})$ sends $\varphi_1 + \varphi_2 \wedge df_1/f_1$, with
   $\varphi_1$ in the span of the $\delta_I$ with $1 \notin I$ and $\varphi_2 = \sum_{1 \in I} a_I
   \delta_{I \setminus \{1\}}$, to $\sum_{1 \in I} a_I \delta_{I \setminus \{1\}}|_{D_1}$; and
   $\gamma_1 \colon \Omega^a_X(\log (D - D_1)) \to \Omega^a_{D_1}(\log (D - D_1)|_{D_1})$ is the
   restriction of forms. These give three exact sequences:

    $$0 \to \Omega^1_X \to \Omega^1_X(\log D) \to \bigoplus_{j=1}^r \mathcal{O}_{D_j} \to 0,$$

    $$0 \to \Omega^a_X(\log (D - D_1)) \to \Omega^a_X(\log D) \xrightarrow{\beta_1}
    \Omega^{a-1}_{D_1}(\log (D - D_1)|_{D_1}) \to 0,$$

    $$0 \to \Omega^a_X(\log D)(-D_1) \to \Omega^a_X(\log (D - D_1)) \xrightarrow{\gamma_1}
    \Omega^a_{D_1}(\log (D - D_1)|_{D_1}) \to 0.$$

For a normal crossing divisor $D = \sum_j \alpha_j D_j$ with multiplicities, $\Omega^a_X(\log D)$
means $\Omega^a_X(\log D_{\mathrm{red}})$.

The analytic counterpart over a complex manifold, with its comparison to the cohomology of $U$, is
the [logarithmic de Rham complex and Poincaré residue](../mixed-hodge-structures-and-degenerations/logarithmic-de-rham-complex-and-residue.md).

## Depends on

- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  the reduced divisor $D$ with nonsingular components meeting transversally

## Proof depends on

- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  the local parameters defining the components through a point

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Lecture 2, Definition 2.1, Properties 2.2 with their
  proof and Properties 2.3, pp. 11–13; Notation 3.1 d), p. 19.
