# Martingale measures for a random walk with retirement

Let $(X_n)_{n \ge 0}$, $X_n = X_0 (1 + \varepsilon)^{\sum_{i \le n} R_i}$, be a [random walk with retirement](random-walk-with-retirement.md) on $(\Omega, \mathcal G, (\mathcal G_n)_{n \ge 0}, P)$, and let $(\alpha_n)_{n \ge 1}$ be a predictable process ($\alpha_n$ is $\mathcal G_{n-1}$-measurable) with values in $[0, 1]$. Put

$$\lambda_n = \frac{(1 - \alpha_n)(1 + \varepsilon)}{2 + \varepsilon}, \qquad \mu_n = \frac{1 - \alpha_n}{2 + \varepsilon},$$

so that $\alpha_n + \lambda_n + \mu_n = 1$ and

$$\alpha_n + (1 + \varepsilon)^{-1}\lambda_n + (1 + \varepsilon)\mu_n = 1.$$

Let $A_n = \{R_n = 0\}$ ($A_0 = \emptyset$), fix versions $p_{n,x}$ of the [conditional probabilities](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) $P(R_n = x \mid \mathcal G_{n-1})$, $x \in \{-1, 0, 1\}$, write $c_{n,0} = \alpha_n$, $c_{n,-1} = \lambda_n$, $c_{n,1} = \mu_n$, and define

$$Z_n = \begin{cases} 1 & \text{on } A_{n-1},\\ \sum_{x} c_{n,x}\, 1_{\{R_n = x\}} / p_{n,x} & \text{on } (\Omega \setminus A_{n-1}) \cap \{p_{n,-1}, p_{n,0}, p_{n,1} > 0\},\\ 0 & \text{elsewhere,} \end{cases} \qquad L_n = \prod_{i=1}^n Z_i .$$

1. If $\lim_{n \to \infty} E[L_n 1_{\Omega \setminus A_n}] = 0$, then $L = \lim_n L_n$ exists almost surely, $Q(B) = E[L 1_B]$, $B \in \mathcal G$, is a [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) with $Q(B) = 0$ whenever $P(B) = 0$, and:

    - $X$ is a [martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md) under $Q$ with respect to $(\mathcal G_n)$;
    - for every $n \ge 1$, $\alpha_n$ is a version of $Q(R_n = 0 \mid \mathcal G_{n-1})$ on $\{R_{n-1} \ne 0\}$:

        $$Q(B \cap \{R_n = 0\} \cap \{R_{n-1} \ne 0\}) = E_Q[\alpha_n 1_{B \cap \{R_{n-1} \ne 0\}}]$$

        for all $B \in \mathcal G_{n-1}$.

   If moreover $\alpha_n \in (0, 1)$ almost surely for every $n$, then $Q$ and $P$ have the same null sets.

2. The hypothesis of part 1 holds whenever $\operatorname{ess\,sup} \prod_{i=1}^n (1 - \alpha_i) \to 0$ as $n \to \infty$, the essential supremum taken with respect to $P$.

Part 1 is the implication obtained in the proof of Lemma 2.4 from the identity $E[L] = 1 - \lim_n E[L_n 1_{\Omega \setminus A_n}]$; the hypothesis of part 2 implies both the hypothesis of part 1 and condition (3) of Lemma 2.4, $\lim_n E[\prod_{i \le n}(1 - \alpha_i)] = 0$.

## Depends on

- [Random walk with retirement](random-walk-with-retirement.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof

All random variables below are nonnegative, so all expectations exist in $[0, \infty]$ and no integrability condition is needed. By condition 1 of a random walk with retirement, $A_{n-1} \subseteq A_n$ up to a null set, and $R_n = 0$ almost surely on $A_{n-1}$. By condition 2, $p_{n,x} > 0$ almost surely on $\Omega \setminus A_{n-1}$.

1. *Conditioning with nonnegative factors.* Let $C \in \mathcal G$, let $p$ be a version of $P(C \mid \mathcal G_{n-1})$ and let $h \ge 0$ be $\mathcal G_{n-1}$-measurable. Then $p \ge 0$ almost surely (apply the definition to $\{p < 0\}$), and $E[h 1_C] = E[h p]$. This holds for $h = 1_B$, $B \in \mathcal G_{n-1}$, by the definition of conditional expectation; for nonnegative simple $h$ by linearity; and for general $h$ by monotone convergence along simple $h_m \uparrow h$, applied to both sides.
2. *One step.* For $h \ge 0$ $\mathcal G_{n-1}$-measurable and $x \in \{-1, 0, 1\}$,

    $$E[h Z_n 1_{\{R_n = x\}}] = E\bigl[h\,(c_{n,x} 1_{\Omega \setminus A_{n-1}} + 1_{\{x = 0\}} 1_{A_{n-1}})\bigr].$$

    On $\Omega \setminus A_{n-1}$ apply step 1 to $C = \{R_n = x\}$ and the factor

    $$h\, c_{n,x} 1_{\Omega \setminus A_{n-1}} 1_{\{p_{n,x} > 0\}} / p_{n,x}.$$

    On $A_{n-1}$, $Z_n = 1$ and $R_n = 0$ almost surely. Summing over $x$ with weights $1$, $(1 + \varepsilon)^x$ and $1_{\{x \ne 0\}}$ gives

    $$E[h Z_n] = E[h], \qquad E[h Z_n (1 + \varepsilon)^{R_n}] = E[h], \qquad E[h Z_n 1_{\Omega \setminus A_n}] = E[h (1 - \alpha_n) 1_{\Omega \setminus A_{n-1}}].$$

    Applied with $h L_{n-1}$ in place of $h$: $E[L_n h] = E[L_{n-1} h]$, and so $E[L_m h] = E[L_n h]$ for $m \ge n$ and $h \ge 0$ $\mathcal G_n$-measurable. In particular $E[L_n] = 1$.

3. *The limit density.* By condition 3, almost every $\omega$ lies in some $A_n$. Since $Z_m = 1$ on $A_{m-1}$, $L_m = L_n$ on $A_n$ for $m \ge n$, so $L = \lim_m L_m$ exists almost surely and $L 1_{A_n} = L_n 1_{A_n} \uparrow L$. By monotone convergence,

    $$E[L] = \lim_n E[L_n 1_{A_n}] = 1 - \lim_n E[L_n 1_{\Omega \setminus A_n}] = 1$$

    under the hypothesis of part 1. Monotone convergence also gives countable additivity of $Q(B) = E[L 1_B]$, so $Q$ is a probability measure, and $P(B) = 0$ implies $Q(B) = 0$.

4. *$Q$ restricted to $\mathcal G_n$.* For $B \in \mathcal G_n$, Fatou's lemma and step 2 give $E[L 1_B] \le \liminf_m E[L_m 1_B] = E[L_n 1_B]$, and the same for $\Omega \setminus B$. The two inequalities add up to $1 = E[L] \le E[L_n] = 1$, so both are equalities. By linearity and monotone convergence, $E_Q[h] = E[L_n h]$ for every $\mathcal G_n$-measurable $h \ge 0$.
5. *Martingale property.* $X_n \le X_0 (1 + \varepsilon)^n$, so $E_Q[X_n] < \infty$. For $B \in \mathcal G_{n-1}$, steps 4 and 2 give

    $$E_Q[X_n 1_B] = E[L_{n-1} X_{n-1} 1_B Z_n (1 + \varepsilon)^{R_n}] = E[L_{n-1} X_{n-1} 1_B] = E_Q[X_{n-1} 1_B].$$

6. *Retirement probabilities.* For $B \in \mathcal G_{n-1}$, steps 4 and 2 with $x = 0$ and $h = L_{n-1} 1_{B \setminus A_{n-1}}$ give

    $$Q(B \cap \{R_n = 0\} \setminus A_{n-1}) = E[L_{n-1} 1_{B \setminus A_{n-1}} \alpha_n] = E_Q[\alpha_n 1_{B \setminus A_{n-1}}].$$

7. *Equivalence.* If $\alpha_n \in (0, 1)$, then $\alpha_n, \lambda_n, \mu_n > 0$, so each $Z_n > 0$ almost surely, and so is $L$, which is a finite product of the $Z_n$ on each $A_m$. Hence $Q(B) = E[L 1_B] > 0$ whenever $P(B) > 0$.
8. *Part 2.* Let $D_n = \prod_{i \le n} (1 - \alpha_i)$, a $\mathcal G_{n-1}$-measurable quantity, and $M_n = L_n 1_{\Omega \setminus A_n} / D_n$ on $\{D_n > 0\}$, $M_n = 0$ elsewhere. Step 2 with the factor $h = L_{n-1} 1_{\{D_n > 0\}} / D_n$ gives

    $$E[M_n] = E\bigl[L_{n-1} 1_{\Omega \setminus A_{n-1}} 1_{\{D_n > 0\}} (1 - \alpha_n) / D_n\bigr] \le E[M_{n-1}],$$

    because $D_n = D_{n-1}(1 - \alpha_n)$ and $D_n > 0$ implies $D_{n-1} > 0$. So $E[M_n] \le E[M_0] = 1$. On $\{D_n = 0\}$ some $\alpha_i = 1$ with $i \le n$, so $\lambda_i = \mu_i = 0$ and $Z_i = 0$ on $\{R_i \ne 0\} \supseteq \Omega \setminus A_n$ (up to a null set); thus $L_n 1_{\Omega \setminus A_n} = M_n D_n$ almost surely, and

    $$E[L_n 1_{\Omega \setminus A_n}] \le \operatorname{ess\,sup} D_n \cdot E[M_n] \le \operatorname{ess\,sup} D_n \to 0.$$

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma 2.4, the construction of $dQ^\alpha/dP$ in its proof, equations (3)–(7).
