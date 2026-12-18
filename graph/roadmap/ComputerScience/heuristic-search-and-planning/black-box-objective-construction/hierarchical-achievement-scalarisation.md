# Hierarchical achievement scalarisation of several objectives

Three objectives ranked by importance, each with a tolerance, are merged into one scalar objective: at a point it returns the most important objective whose tolerance is missed, shifted so the pieces are comparable, and the shifted main objective where every tolerance is met. The statement below is the published three-objective pseudo-code.

Let $f_0, f_1, f_2$ be objectives to be minimized, ordered by decreasing importance, and let $\mathcal{Y}$ be a finite nonempty set of observed parameter points. Fix relative tolerances $\tilde{f}^{\mathrm{tol}}_0, \tilde{f}^{\mathrm{tol}}_1, \tilde{f}^{\mathrm{tol}}_2 \in [0,1]$ in advance. Write $\mathcal{Y}_{-1} = \mathcal{Y}$ and define, for $k = 0, 1, 2$, the absolute tolerance and the next eligible set by

$$
f^{\mathrm{tol}}_k = \tilde{f}^{\mathrm{tol}}_k \Big[ \max_{\boldsymbol{x}_i \in \mathcal{Y}_{k-1}} f_k(\boldsymbol{x}_i) - \min_{\boldsymbol{x}_i \in \mathcal{Y}_{k-1}} f_k(\boldsymbol{x}_i) \Big] ,
\qquad
\mathcal{Y}_{k} = \{ \boldsymbol{x}_i \in \mathcal{Y}_{k-1} : f_k(\boldsymbol{x}_i) \le f^{\mathrm{tol}}_k \} ,
$$

requiring $\mathcal{Y}_{-1}$, $\mathcal{Y}_{0}$ and $\mathcal{Y}_{1}$ to be nonempty, and the three shifts

$$
f^{\min}_0 = \min_{\boldsymbol{x}_i \in \mathcal{Y}} f_0(\boldsymbol{x}_i) , \qquad f^{\min}_1 = \min_{\boldsymbol{x}_i \in \mathcal{Y}_0} f_1(\boldsymbol{x}_i) , \qquad f^{\min}_2 = \min_{\boldsymbol{x}_i \in \mathcal{Y}_1} f_2(\boldsymbol{x}_i) .
$$

The scalarised objective has four branches, selected by the first tolerance a point misses:

$$
\chi(\boldsymbol{x}) = \begin{cases}
f_0(\boldsymbol{x}) , & f_0(\boldsymbol{x}) > f^{\mathrm{tol}}_0 , \\
f_1(\boldsymbol{x}) - f^{\min}_0 , & f_0(\boldsymbol{x}) \le f^{\mathrm{tol}}_0 \text{ and } f_1(\boldsymbol{x}) > f^{\mathrm{tol}}_1 , \\
f_2(\boldsymbol{x}) - f^{\min}_1 , & f_0(\boldsymbol{x}) \le f^{\mathrm{tol}}_0 ,\; f_1(\boldsymbol{x}) \le f^{\mathrm{tol}}_1 \text{ and } f_2(\boldsymbol{x}) > f^{\mathrm{tol}}_2 , \\
f_0(\boldsymbol{x}) - f^{\min}_2 , & f_k(\boldsymbol{x}) \le f^{\mathrm{tol}}_k \text{ for } k = 0, 1, 2 .
\end{cases}
$$

Four conventions are part of the statement, and $\chi$ is defined at every point $\boldsymbol{x}$, observed or not. Every test is $\le$, in the eligible sets and in the branches alike, so a point whose objective equals its tolerance counts as satisfying it. Each shift is the minimum of the *preceding* objective over *its own* eligible set, as displayed, which is why the branch for $f_1$ subtracts a minimum of $f_0$. The absolute tolerance is the relative factor times the observed range of $f_k$ over the preceding eligible set, with no further offset, and it is compared directly against values of $f_k$. And the tolerances, shifts and eligible sets are recomputed from the observations at each iteration, so $\chi$ depends on the data as well as on $\boldsymbol{x}$.

## Context

Graduate. The multi-objective scalarisation of Häse, Roch and Aspuru-Guzik for self-driving laboratories, where a chemist states a priority order and tolerances rather than weights; it feeds a single-objective planner such as kernel-density acquisition.

## Sources

- Florian Häse, Loïc M. Roch and Alán Aspuru-Guzik, *Chimera: enabling hierarchy based multi-objective optimization for self-driving laboratories*, Chemical Science 9 (2018) 7642–7655, read in the publisher's open-access record, whose equation displays and figure are images: Figure 1C for the three-objective pseudo-code this page states, with its $\le$ tests, its shifts $f^{\min}_0 = \min_{\mathcal{Y}} f_0$, $f^{\min}_1 = \min_{\mathcal{Y}_0} f_1$, $f^{\min}_2 = \min_{\mathcal{Y}_1} f_2$ and its four returns, and Figure 1D for the same function with a single all-met term; Eq. 1 for the absolute tolerance, a relative factor times the observed range with no offset; the text before Eq. 1, where the range is taken over the subset in which the objective one level up the hierarchy satisfies its tolerance criteria. DOI [10.1039/c8sc02239a](https://doi.org/10.1039/c8sc02239a), PMC6182568.
