# Integrable logarithmic connections and their residues

Let $X$ be a nonsingular variety over an algebraically closed field $k$ and $D = \sum_{j=1}^r D_j$ a
reduced normal crossing divisor on $X$, with the sheaves $\Omega^a_X(\log D)$ of
[logarithmic differential forms](logarithmic-differential-forms.md) and the map $\beta_1 \colon
\Omega^1_X(\log D) \to \mathcal{O}_{D_1}$ of their residue sequence along $D_1$.

A **logarithmic connection along $D$** on a locally free coherent sheaf $\mathcal{E}$ on $X$ is a
$k$-linear map $\nabla \colon \mathcal{E} \to \Omega^1_X(\log D) \otimes \mathcal{E}$ obeying the
Leibniz rule $\nabla(f e) = f \nabla(e) + df \otimes e$ for local sections $f$ of $\mathcal{O}_X$
and $e$ of $\mathcal{E}$. It extends to maps $\nabla_a \colon \Omega^a_X(\log D) \otimes
\mathcal{E} \to \Omega^{a+1}_X(\log D) \otimes \mathcal{E}$, $\nabla_a(\omega \otimes e) = d\omega
\otimes e + (-1)^a \omega \wedge \nabla(e)$. When every composite $\nabla_{a+1} \circ \nabla_a$
vanishes, $\nabla$ is called **integrable**, and $(\Omega^\bullet_X(\log D) \otimes \mathcal{E},
\nabla_\bullet)$ is then the **logarithmic de Rham complex** of $(\mathcal{E}, \nabla)$. Following
$\nabla$ by $\beta_1 \otimes \mathrm{id}$ gives the **residue** of an integrable logarithmic
connection along $D_1$:

$$\operatorname{Res}_{D_1}(\nabla) \colon \mathcal{E} \xrightarrow{\nabla} \Omega^1_X(\log D) \otimes
\mathcal{E} \xrightarrow{\beta_1 \otimes \mathrm{id}} \mathcal{O}_{D_1} \otimes \mathcal{E}.$$

1. $\operatorname{Res}_{D_1}(\nabla)$ is $\mathcal{O}_X$-linear, and it is the restriction map
   $\mathcal{E} \to \mathcal{O}_{D_1} \otimes \mathcal{E}$ followed by an endomorphism of
   $\mathcal{E}|_{D_1}$, for which the same symbol $\operatorname{Res}_{D_1}(\nabla)$ is used.
2. Writing $\gamma_1$ for the restriction of forms to $D_1$, the following square commutes, its top
   arrow being $\nabla_a$ applied to the subsheaf $\Omega^a_X(\log (D - D_1)) \otimes \mathcal{E}$:

    $$\begin{CD} \Omega^a_X(\log (D - D_1)) \otimes \mathcal{E} @>{\nabla_a}>> \Omega^{a+1}_X(\log D)
    \otimes \mathcal{E} \\ @V{\gamma_1 \otimes \mathrm{id}}VV @VV{\beta_1 \otimes \mathrm{id}}V \\
    \Omega^a_{D_1}(\log (D - D_1)|_{D_1}) \otimes \mathcal{E} @>{(-1)^a \mathrm{id} \otimes
    \operatorname{Res}_{D_1}(\nabla)}>> \Omega^a_{D_1}(\log (D - D_1)|_{D_1}) \otimes \mathcal{E}
    \end{CD}$$

3. Given integers $\mu_j$ and $B = \sum_j \mu_j D_j$, the connection $\nabla$ gives rise to an
   integrable logarithmic connection $\nabla^B$ along $D$ on the twist $\mathcal{E}(B) =
   \mathcal{E} \otimes \mathcal{O}_X(B)$, whose residues are $\operatorname{Res}_{D_j}(\nabla^B) =
   \operatorname{Res}_{D_j}(\nabla) - \mu_j \cdot \mathrm{id}$ for all $j$.

## Depends on

- [Logarithmic differential forms along a normal crossing divisor](logarithmic-differential-forms.md),
  for $\Omega^a_X(\log D)$ and the maps $\beta_1$ and $\gamma_1$

## Proof depends on

- [Logarithmic differential forms along a normal crossing divisor](logarithmic-differential-forms.md),
  for the local frame $\delta_I$ in which the residue and the twist by $B$ are computed

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Definitions 2.4 and 2.5, Lemmas 2.6 and 2.7 with their
  proofs, pp. 13–15.
