# A faster subbundle has an invariant complement

**Lemma (Filip, Lemma 2.3.3).** Let $(X,\mathcal B,\mu)$ be a probability space, let $T:X\to X$ be an ergodic measure-preserving transformation, and let $M:X\to GL_d(\mathbb R)$ be measurable, with $d\ge 2$. Equip $\mathbb R^d$ with its Euclidean norm and matrices with the induced operator norm. Assume $x\mapsto\max\{0,\log\|M(x)\|\}$ is integrable. Let $E_x\subset\mathbb R^d$ be a measurable family of nonzero proper subspaces, defined almost everywhere, with $M(x)E_x=E_{Tx}$ almost everywhere. Give $E_x$ the restricted Euclidean norm and $F_x=\mathbb R^d/E_x$ the induced quotient norm, and write $p_x:\mathbb R^d\to F_x$ for the quotient map.

For each integer $n\ge 1$, write $P_n(x)=M(T^{n-1}x)\cdots M(x)$. On a forward-invariant set of full measure where $M(x)E_x=E_{Tx}$, the product induces the restriction $P_n^E(x):E_x\to E_{T^n x}$ and the quotient map $P_n^F(x):F_x\to F_{T^n x}$ for every $n$. Suppose there are real numbers $\lambda_E>\lambda_F$ such that, for almost every fixed $x$, as $n\to\infty$ the functions $e\mapsto n^{-1}\log\|P_n^E(x)e\|$ converge uniformly to $\lambda_E$ over unit vectors in $E_x$, and the functions $f\mapsto n^{-1}\log\|P_n^F(x)f\|$ converge uniformly to $\lambda_F$ over unit vectors in $F_x$.

Then there is a measurable family of linear sections $\sigma_x:F_x\to\mathbb R^d$ such that, almost everywhere, $p_x\sigma_x=\mathrm{id}_{F_x}$, $\mathbb R^d=E_x\oplus\sigma_x(F_x)$, and $M(x)\sigma_x(F_x)=\sigma_{Tx}(F_{Tx})$.

## Proof depends on

- [An integrable observable at the endpoint is sublinear](../ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/tendsto-comp-div-at-top.md)

## Sources

- S. Filip, [*Notes on the Multiplicative Ergodic Theorem*](https://arxiv.org/abs/1710.10694), Remark 2.3.2 and Lemma 2.3.3, pp. 8–9, (2.3.4)–(2.3.5); proof in §2.5, pp. 11–13, especially (2.5.3)–(2.5.6).
