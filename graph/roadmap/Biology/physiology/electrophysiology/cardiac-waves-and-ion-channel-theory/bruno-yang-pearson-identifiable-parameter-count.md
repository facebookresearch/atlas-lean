# Bruno-Yang-Pearson identifiable-parameter bound for channel gating

For a Markov gating model with interconductance rank $R$ that admits a manifest-interconductance-rank representation, that representation generates the same single-channel record with at most $R(N_O+N_C-R)$ bidirectional links, so the record determines at most $2R(N_O+N_C-R)$ rate quantities.

Let $Q$ generate a finite irreducible Markov chain with $N_O\ge1$ open and $N_C\ge1$ closed states, whose open-to-closed block has rank $R$, $1\le R\le\min(N_O,N_C)$. Suppose $Q'=S^{-1}QS$ is in the manifest-interconductance-rank (MIR) form of the source for some block-diagonal $S=\operatorname{diag}(S_O,S_C)$ with $S_Ou_O=u_O$ and $S_Cu_C=u_C$; the source shows such an $S$ exists under nondegeneracy conditions stated in its supporting information, and it need not exist in general.

**Theorem (Bruno, Yang and Pearson, 2005).** Under the hypotheses above $Q'$ generates the same law of the stationary open/closed record as $Q$, and has at most

$$
R\,(N_O+N_C-R)
$$

bidirectional links between states, i.e. at most $2R(N_O+N_C-R)$ rate slots, counted before any detailed-balance constraint; its canonical rates may be negative. Hence, on any family of models each admitting an MIR representation, the record depends on at most $2R(N_O+N_C-R)$ real quantities, which is $2N_ON_C$ at full rank.

## Depends on

None.

## Proof depends on

- [Fredkin-Rice and Kienker equivalence of aggregated Markov gating models](kienker-equivalence-of-aggregated-gating-models.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Aggregated gating models with interconductance rank R and the manifest-interconductance-rank form, whose open-to-closed coupling uses R independent open-closed links in total
2. Invariance of the observed law under row-sum-preserving block similarity, so a model and any MIR representative of it give the same record
3. Count of rate slots in the MIR form and the resulting bound on identifiable quantities for models admitting an MIR representation

## Sources

- [W. J. Bruno, J. Yang and J. E. Pearson, *Using independent open-to-closed transitions to simplify aggregated Markov models of ion channel gating kinetics*, Proc. Natl. Acad. Sci. USA 102 (2005), 6326-6331](https://doi.org/10.1073/pnas.0409110102)
