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

Four conventions are part of the statement. Every test is $\le$, in the eligible sets and in the branches alike, so a point whose objective equals its tolerance counts as satisfying it. Each shift is the minimum of the *preceding* objective over *its own* eligible set, as displayed, which is why the branch for $f_1$ subtracts a minimum of $f_0$. The absolute tolerance is the relative factor times the observed range of $f_k$ over the preceding eligible set, with no further offset, and it is compared directly against values of $f_k$: with observations $\{5, 7\}$ and relative tolerance $1$ the tolerance is $2$, which admits neither point, so no claim that the tolerance admits the observed range is made. And the tolerances, shifts and eligible sets are recomputed from the observations at each iteration, so $\chi$ depends on the data as well as on $\boldsymbol{x}$. No Pareto guarantee follows from the construction.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal development takes the three objectives, a finite nonempty observation set with the nonemptiness of $\mathcal{Y}_{-1}, \mathcal{Y}_0, \mathcal{Y}_1$ as a hypothesis, and relative tolerances in $[0,1]$; it defines the eligible sets, tolerances and shifts by the displays and $\chi$ by the four branches, which are exhaustive and mutually exclusive, so $\chi$ is well defined.

**Extension to $n$ objectives.** The same branching reads off for any $n \ge 1$, and this extension is this page's, not a formula the paper prints. With the *success* weight $w_k(\boldsymbol{x}) = \mathbb{1}(f_k(\boldsymbol{x}) \le f^{\mathrm{tol}}_k)$ and $\bar{w}_k = 1 - w_k$, and with $f^{\min}_k = \min_{\boldsymbol{x}_i \in \mathcal{Y}_{k-1}} f_k(\boldsymbol{x}_i)$ as above,

$$
\chi_n(\boldsymbol{x}) = \bar{w}_0(\boldsymbol{x}) f_0(\boldsymbol{x}) + \sum_{k=1}^{n-1} \Big( \prod_{m=0}^{k-1} w_m(\boldsymbol{x}) \Big) \bar{w}_k(\boldsymbol{x}) \big( f_k(\boldsymbol{x}) - f^{\min}_{k-1} \big) + \Big( \prod_{m=0}^{n-1} w_m(\boldsymbol{x}) \Big) \big( f_0(\boldsymbol{x}) - f^{\min}_{n-1} \big) ,
$$

whose $n = 3$ case is the four branches above. It carries the same nonemptiness hypotheses and the same conventions.

**A smooth variant.** Replacing $w_k$ by the bounded logistic weight

$$
\theta_k(\boldsymbol{x}) = \Big[ 1 + \exp\Big( -\frac{f^{\mathrm{tol}}_k - f_k(\boldsymbol{x})}{\tau} \Big) \Big]^{-1} , \qquad \tau > 0 ,
$$

which the paper prints with that argument, and $\bar{w}_k$ by $1 - \theta_k$, which it does not print, gives a continuous function for continuous objectives. Away from ties $\theta_k \to w_k$ and $1 - \theta_k \to \bar{w}_k$ pointwise as $\tau \to 0^{+}$, while at a tie both weights equal $1/2$ for every $\tau$, so the smoothed objective does not reproduce the hard branching there and is not claimed to inherit the hierarchy.

**The printed equations, recorded as they stand.** The paper's displayed formulas do not agree with the pseudo-code above, and they do not agree among themselves; they are noted here as evidence about the source, not as an erratum and not as a description of software. The printed step takes the value $0$ when an objective equals its tolerance, so equality counts as a miss there, against the $\le$ tests of the pseudo-code. The two printed equalities for the complementary weight disagree at that tie: read as a signed step it is $0$ there, read as one minus the success weight it is $1$, so the printed symbols fix no common value at equality, and a no-ties hypothesis does not repair the rest. Away from ties the general formula keys its first and last terms to the *success* weight, so taken literally it responds to the first objective that *satisfies* its tolerance, where the pseudo-code returns the first that misses. The middle term of that formula places the all-met shifted value inside its product, so with two surviving factors and a shifted value of $2$ the printed term is $4$ where one factor gives $2$. And the prose before it shifts an objective by the minimum of the preceding objective over the region where that objective *misses* its tolerance, where the pseudo-code takes the minimum over the preceding *eligible* set: observed values $\{0, 1, 2\}$ with tolerance $1$ give $2$ for the first reading and $0$ for the second. The missed region can also be empty when the eligible sets are not — all observations with $f_0 = -1$ and relative tolerance $0$ leave that minimum undefined — so the prose reading needs a nonemptiness hypothesis the figure's does not.

## Context

Graduate. The multi-objective scalarisation of Häse, Roch and Aspuru-Guzik for self-driving laboratories, where a chemist states a priority order and tolerances rather than weights; it feeds a single-objective planner such as kernel-density acquisition.

## Sources

- Florian Häse, Loïc M. Roch and Alán Aspuru-Guzik, *Chimera: enabling hierarchy based multi-objective optimization for self-driving laboratories*, Chemical Science 9 (2018) 7642–7655, read in the publisher's open-access record, whose equation displays and figure are images: Figure 1C for the three-objective pseudo-code this page states, with its $\le$ tests, its shifts $f^{\min}_0 = \min_{\mathcal{Y}} f_0$, $f^{\min}_1 = \min_{\mathcal{Y}_0} f_1$, $f^{\min}_2 = \min_{\mathcal{Y}_1} f_2$ and its four returns, and Figure 1D for the same function with a single all-met term; Eq. 1 for the absolute tolerance, a relative factor times the observed range with no offset; the text before Eq. 1, where the range is taken over the subset in which the objective one level up the hierarchy satisfies its tolerance criteria; Eq. 6 for the logistic weight; and Eqs. 2–5 with the prose before Eq. 5, recorded in the expansion as the printed formulas they are. DOI [10.1039/c8sc02239a](https://doi.org/10.1039/c8sc02239a), PMC6182568.
