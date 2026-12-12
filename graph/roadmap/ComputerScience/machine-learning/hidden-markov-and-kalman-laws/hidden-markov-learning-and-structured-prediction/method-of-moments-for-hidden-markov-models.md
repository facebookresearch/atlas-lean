# Anandkumar-Hsu-Kakade: method of moments for hidden Markov models via observable operators

Viewing three consecutive observations of a hidden Markov model as a three-view mixture, observable operators built from second and third moments recover the observation matrix, and a second observable operator then recovers the transition matrix.

**Theorem (Anandkumar–Hsu–Kakade).** Let a hidden Markov model have $k$ hidden states, initial law $\pi$, transition matrix $T$ with $\Pr[h_{t+1}=i\mid h_t=j]=T_{ij}$, and observations $x_t\in\mathbb R^d$ conditionally independent given the states with $\mathbb E[x_t\mid h_t=i]=Oe_i$. Conditional on $h_2$, the observations $x_1,x_2,x_3$ are independent, forming a three-view mixture with weights and view means

$$
w=T\pi,\qquad M_1=O\operatorname{diag}(\pi)T^\top\operatorname{diag}(T\pi)^{-1},\qquad M_2=O,\qquad M_3=OT .
$$

Assume non-degeneracy: $w_j>0$ for all $j$ and $M_1,M_2,M_3$ have rank $k$. For views $(u,v,z)$ a permutation of $(1,2,3)$, matrices $U_u,U_v$ with $U_u^\top M_u$ and $U_v^\top M_v$ invertible, and $\eta\in\mathbb R^d$, define $P_{u,v}=\mathbb E[x_u\otimes x_v]$, $P_{u,z,v}(\eta)=\mathbb E[x_u\langle\eta,x_z\rangle\otimes x_v]$ and the observable operator

$$
B_{u,z,v}(\eta)=(U_u^\top P_{u,z,v}(\eta)U_v)(U_u^\top P_{u,v}U_v)^{-1}=(U_u^\top M_u)\operatorname{diag}(M_z^\top\eta)(U_u^\top M_u)^{-1}.
$$

(1) With target view $z=2$, the eigenvalues of $B_{1,2,3}$-type operators over several $\eta$ determine the columns of $M_2=O$ up to a permutation of the states. (2) Given $O$, the operator with target view $2$ and outer views $3,1$, namely $B_{3,2,1}(\eta)=(U_3^\top P_{3,2,1}(\eta)U_1)(U_3^\top P_{3,1}U_1)^{-1}=(U_3^\top OT)\operatorname{diag}(O^\top\eta)(U_3^\top OT)^{-1}$ (written $B_{3,1,2}$ in the source, whose convention puts the target view last), has eigenvalues $O^\top\eta$ matched with the columns of $O$; if these are distinct, its matrix $\mathcal R$ of right eigenvectors satisfies $(U_3^\top O)^{-1}\mathcal R=T$ up to scaling of columns, and normalizing columns to sum to one recovers $T$, with the same state labelling as $O$ (assuming $U_3^\top O$ invertible). (3) Let the algorithm choose its directions $\eta$ by a rotation $\Theta$ that is uniform on the orthogonal $k\times k$ matrices and independent of the data, and let the pair and the triple moments be estimated from independent parts of the sample. Suppose that for $N\ge N_0$ and $0<\delta<\delta_0$ the empirical moments satisfy $\|\hat P_{u,v}-P_{u,v}\|_2\le C_{u,v}f(N,\delta)$ and $\|\hat P_{u,z,v}(\eta)-P_{u,z,v}(\eta)\|_2\le C_{u,z,v}\|\eta\|_2f(N,\delta)$ with probability at least $1-\delta$. Then the algorithm's estimates $\hat\mu_{z,j}$ of the columns of $M_z$ satisfy $\|\hat\mu_{z,j}-M_ze_{\tau(j)}\|_2\le\epsilon\max_{j'}\|M_ze_{j'}\|_2$ for a permutation $\tau$, with probability at least $1-5\delta$, whenever $f(N,\delta/k)$ and $f(N,\delta)$ are both below explicit thresholds of the source. These are proportional to $\epsilon$ and depend polynomially on $\min_{i\ne j}\|M_z(e_i-e_j)\|_2$, the $k$-th singular values of the moment matrices used, the operator norm of the third-moment tensor $P_{u,z,v}$, $1/k$, the condition number of the matrices $M$ involved, the constants $C$ and $\delta/\ln(k/\delta)$. The random rotation is needed: a fixed projection can merge distinct columns, as projection along $(1,1)$ does with $e_1$ and $e_2$.

## Expansion

The middle state makes the three observations a multi-view mixture; each observable operator is similar to a diagonal matrix of target-view means, so its spectrum reveals that view's means. Recovering $M_3=OT$ alone does not separate $O$ from $T$ (for instance $(O,T)=(M,I)$ and $(I,M)$ give the same $M_3$), which is why the observation matrix is recovered from view $2$ and the transition matrix from the eigenvectors of the operator $B_{3,2,1}$ whose target is view $2$ (the source's $B_{3,1,2}$). The finite-sample statement is the source's perturbation theorem; its dependence on singular values of the moment matrices includes the smallest mixture weight. A good expansion adds pages for the multi-view representation, observable operators, the transition-recovery step and the perturbation analysis with a random rotation.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Generic identifiability of latent structure models via Kruskal's theorem](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/generic-identifiable-fixed-proportions.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Generic identifiability of latent structure models via Kruskal's theorem](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/generic-identifiable-fixed-proportions.md)
- [Nonparametric identifiability of finite-state hidden Markov models](nonparametric-identifiability-of-hidden-markov-models.md)

## Sources

- A. Anandkumar, D. Hsu, S. M. Kakade, *A method of moments for mixture models and hidden Markov models*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, 2012 (numbering as in arXiv:1203.0683v3). Conditions 3.1-3.2, Lemma 3.2, Theorem 3.1, Proposition 4.2 and the paragraph following it. [https://proceedings.mlr.press/v23/anandkumar12.html](https://proceedings.mlr.press/v23/anandkumar12.html)
- A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade, M. Telgarsky, *Tensor decompositions for learning latent variable models*, Journal of Machine Learning Research 15:2773-2832, 2014. Section 3.3 (hidden Markov models as multi-view models). [https://jmlr.org/papers/v15/anandkumar14b.html](https://jmlr.org/papers/v15/anandkumar14b.html)
