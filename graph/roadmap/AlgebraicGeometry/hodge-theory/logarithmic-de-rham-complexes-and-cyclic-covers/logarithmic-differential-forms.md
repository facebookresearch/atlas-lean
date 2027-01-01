# Logarithmic differential forms along a normal crossing divisor

Fix a nonsingular variety $X$ of dimension $n$ over an algebraically closed field $k$ and a reduced
normal crossing divisor $D = \sum_{j=1}^r D_j$ on $X$, so that the components $D_j$ are nonsingular
and cross transversally. With $\tau \colon U = X \setminus D \to X$ the open inclusion, the
algebraic $a$-forms allowed to have poles of any order along $D$ make up the sheaf
$\Omega^a_X(*D) = \varinjlim_\nu \Omega^a_X(\nu D) = \tau_* \Omega^a_U$, and these sheaves form a
complex under $d$.

Inside $\Omega^a_X(*D)$, the sheaf $\Omega^a_X(\log D)$ of **logarithmic $a$-forms along $D$**
consists of the local sections $\alpha$ for which neither $\alpha$ nor $d\alpha$ has a pole of order
greater than one along $D$. Then:

1. $d$ maps $\Omega^a_X(\log D)$ into $\Omega^{a+1}_X(\log D)$, so that $(\Omega^\bullet_X(\log D),
   d)$ is a subcomplex of $(\Omega^\bullet_X(*D), d)$, and $\Omega^a_X(\log D)$ is the $a$-th
   exterior power of $\Omega^1_X(\log D)$.
2. Each $\Omega^a_X(\log D)$ is a locally free sheaf, with explicit local bases. Near a closed point $p$
   lying on $D_1, \dots, D_s$ and on no other component, pick local parameters $f_1, \dots, f_n$ at
   $p$ with $f_j = 0$ an equation of $D_j$ for $j \le s$; set $\delta_j = df_j / f_j$ when $j \le s$
   and $\delta_j = df_j$ when $j > s$, and $\delta_I = \delta_{j_1} \wedge \dots \wedge
   \delta_{j_a}$ for a subset $I = \{j_1 < \dots < j_a\}$ of $\{1, \dots, n\}$. The forms
   $\delta_I$ with $I$ of size $a$ are then a basis of $\Omega^a_X(\log D)$ around $p$.
3. These bases give three maps. The residue map $\Omega^1_X(\log D) \to \bigoplus_j
   \mathcal{O}_{D_j}$ takes $\sum_j a_j \delta_j$ to the restrictions $(a_j|_{D_j})_{j \le s}$. The
   map $\beta_1 \colon \Omega^a_X(\log D) \to \Omega^{a-1}_{D_1}(\log (D - D_1)|_{D_1})$ writes a
   form as $\varphi_1 + \varphi_2 \wedge df_1/f_1$, where $\varphi_1$ is a combination of the
   $\delta_I$ with $1 \notin I$ and $\varphi_2 = \sum_{1 \in I} a_I \delta_{I \setminus \{1\}}$, and
   sends it to $\sum_{1 \in I} a_I \delta_{I \setminus \{1\}}|_{D_1}$. The map $\gamma_1 \colon
   \Omega^a_X(\log (D - D_1)) \to \Omega^a_{D_1}(\log (D - D_1)|_{D_1})$ restricts forms to $D_1$.
   They fit into three short exact sequences:

    $$0 \to \Omega^1_X \to \Omega^1_X(\log D) \to \bigoplus_{j=1}^r \mathcal{O}_{D_j} \to 0,$$

    $$0 \to \Omega^a_X(\log (D - D_1)) \to \Omega^a_X(\log D) \xrightarrow{\beta_1}
    \Omega^{a-1}_{D_1}(\log (D - D_1)|_{D_1}) \to 0,$$

    $$0 \to \Omega^a_X(\log D)(-D_1) \to \Omega^a_X(\log (D - D_1)) \xrightarrow{\gamma_1}
    \Omega^a_{D_1}(\log (D - D_1)|_{D_1}) \to 0.$$

For a normal crossing divisor $D = \sum_j \alpha_j D_j$ with multiplicities, $\Omega^a_X(\log D)$
stands for $\Omega^a_X(\log D_{\mathrm{red}})$.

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
