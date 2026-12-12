# Colquhoun-Hawkes theorem on single-channel dwell-time distributions

For an ion channel gating as a finite reversible Markov chain, the distribution of open times is a matrix exponential that is a mixture of at most as many exponentials as there are open states, with rates the eigenvalues of the open-to-open rate block.

Let a channel gate as a finite irreducible reversible continuous-time Markov chain with generator $Q$ and equilibrium distribution $p$, with states split into $k_A\ge1$ open states $\mathcal A$ and $k_F\ge1$ shut states $\mathcal F$, and partition $Q$ into blocks $Q_{\mathcal{AA}},Q_{\mathcal{AF}},Q_{\mathcal{FA}},Q_{\mathcal{FF}}$. Let $\phi_{\mathcal A}=p_{\mathcal F}Q_{\mathcal{FA}}/(p_{\mathcal F}Q_{\mathcal{FA}}u_{\mathcal A})$ be the distribution of the state entered at the start of an opening, $u$ denoting a column of ones.

**Theorem (Colquhoun and Hawkes, 1981).** Under the hypotheses above the open times have density

$$
f_o(t)=\phi_{\mathcal A}\,e^{Q_{\mathcal{AA}}t}\,Q_{\mathcal{AF}}\,u_{\mathcal F}=\sum_{j=1}^{k_A}a_j\lambda_je^{-\lambda_jt}\qquad(t>0),
$$

where $\lambda_j>0$ are the eigenvalues of $-Q_{\mathcal{AA}}$ and $a_j\ge0$ sum to $1$; analogous formulas hold for shut times, bursts and the joint distributions of successive intervals.

## Depends on

None.

## Proof depends on

- [Exponential of a complex square matrix](../../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Continuous-time Markov gating model with generator partitioned into open and shut classes and its equilibrium entry probabilities
2. Matrix-exponential survival within the open class and the resulting open-time density
3. Spectral expansion into at most k_A exponentials and the analogous burst and correlation results

## Sources

- [D. Colquhoun and A. G. Hawkes, *On the stochastic properties of single ion channels*, Proc. R. Soc. Lond. B 211 (1981), 205-235](https://doi.org/10.1098/rspb.1981.0003)
- [D. Colquhoun and A. G. Hawkes, *On the stochastic properties of bursts of single ion channel openings and of clusters of bursts*, Phil. Trans. R. Soc. Lond. B 300 (1982), 1-59](https://doi.org/10.1098/rstb.1982.0156)
