# Transition matrix of the weak-mutation regime

For a population size $N$, a selection
strength $\beta$ and a fitness function `f : (Fin n → Bool) → ℝ`, the matrix
$P = \mathrm{weakMutationMatrix}\,N\,\beta\,f$ is

$$P(x, y) = \mathbf{1}_{y = x}\Big(1 - \frac{1}{n}\sum_i p_i(x)\Big) + \frac{1}{n}\sum_i
\mathbf{1}_{y = \mathrm{flipCoord}\,x\,i}\,p_i(x),$$

where $p_i(x) = \mathrm{pFix}\,N\,\beta\,(f(\mathrm{flipCoord}\,x\,i) - f(x))$.

## Sources

- introduced here, for the weak-mutation regime of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Methods, "Transition probabilities" and "Simulations"; Appendix A, Algorithm 1, with local mutations), which is stated there as a process that in each step mutates a site chosen uniformly at random and accepts the mutant with probability $p_{\mathrm{fix}}(\Delta f)$.
