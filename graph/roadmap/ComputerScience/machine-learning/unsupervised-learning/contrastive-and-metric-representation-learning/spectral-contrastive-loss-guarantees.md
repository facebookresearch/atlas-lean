# Provable guarantees for spectral contrastive learning

Minimizing the spectral contrastive loss computes a scaled top eigenspace of the normalized augmentation graph, and when labels are recoverable from augmentations and the graph has large multiway expansion, linear probes on the learned features have small error.

**Theorem (HaoChen–Wei–Gaidon–Ma).** Let $\mathcal X$ be a finite set of augmented data. Natural data $\bar x\sim P_{\bar X}$ have labels $y(\bar x)\in[r]$, and augmentations are drawn from $\mathcal A(\cdot\mid\bar x)$; the augmentation graph has weights $w_{xx'}=\mathbb E_{\bar x}[\mathcal A(x\mid\bar x)\mathcal A(x'\mid\bar x)]$ (a positive semidefinite matrix), degrees $w_x=\sum_{x'}w_{xx'}$, restricted to the $N$ vertices with $w_x>0$, and normalized adjacency $\bar A=D^{-1/2}WD^{-1/2}$ with eigenvalues $1=\nu_1\ge\nu_2\ge\cdots\ge\nu_N\ge0$ and orthonormal eigenvectors $u_1,\dots,u_N$. For $f:\mathcal X\to\mathbb R^k$ with $k<N$ (so that $\nu_{k+1}$ is defined), the spectral contrastive loss is

$$
\mathcal L(f)=-2\,\mathbb E_{x,x^+}\big[f(x)^\top f(x^+)\big]+\mathbb E_{x,x'}\big[(f(x)^\top f(x'))^2\big],
$$

with $(x,x^+)$ two independent augmentations of one $\bar x$ and $x,x'$ augmentations of independent natural data.

1. $\mathcal L(f)=\|\bar A-FF^\top\|_F^2-\|\bar A\|_F^2$ for the matrix $F$ with rows $\sqrt{w_x}f(x)$; hence the minimizers are exactly $F=U_k\Lambda_k^{1/2}Q$, where $U_k=[u_1,\dots,u_k]$ (any orthonormal basis of a tied eigenspace at $\nu_k=\nu_{k+1}$), $\Lambda_k=\operatorname{diag}(\nu_1,\dots,\nu_k)$ and $Q$ is orthogonal. Directions with $\nu_i=0$ contribute zero columns to $U_k\Lambda_k^{1/2}$ before the rotation $Q$; after rotation they need not appear as zero columns.
2. For $B\in\mathbb R^{k\times r}$ let $g_{f,B}(x)=\arg\max_i(f(x)^\top B)_i$ and $\bar g_{f,B}(\bar x)=\arg\max_i\Pr_{x\sim\mathcal A(\cdot\mid\bar x)}[g_{f,B}(x)=i]$ (ties broken arbitrarily), and define the linear probe error $\mathcal E(f)=\min_B\Pr_{\bar x}[y(\bar x)\ne\bar g_{f,B}(\bar x)]$. Let the Dirichlet conductance be $\phi_G(S)=\sum_{x\in S,x'\notin S}w_{xx'}/\sum_{x\in S}w_x$ and the sparsest $m$-partition $\rho_m=\min_{S_1,\dots,S_m}\max_i\phi_G(S_i)$ over partitions of $\mathcal X$ into $m$ nonempty sets. Assume labels are recoverable from augmentations: some classifier $g$ satisfies $\Pr_{\bar x,\,x\sim\mathcal A(\cdot\mid\bar x)}[g(x)\ne y(\bar x)]\le\alpha$. If $2r\le k<N$ and $\rho_{\lfloor k/2\rfloor}>0$, then every minimizer $f^*$ of $\mathcal L$ satisfies

$$
\mathcal E(f^*)\le\tilde O\Big(\frac{\alpha}{\rho_{\lfloor k/2\rfloor}^2}\Big),
$$

and finite-sample analogues hold for empirical minimizers over a realizable function class. If $\rho_{\lfloor k/2\rfloor}=0$ (for example, when the graph has at least $\lfloor k/2\rfloor$ disconnected components) the bound is vacuous and no claim is made.

## Expansion

Expand the Frobenius norm to verify part 1; since $\bar A$ is positive semidefinite, Eckart–Young identifies the best approximation of rank at most $k$ of the form $FF^\top$, which forces the singular values of $F$ to be $\nu_i^{1/2}$. For part 2, the recoverability assumption bounds the mass of label-indicator vectors outside the top eigenspace by $\alpha$ divided by the eigengap $1-\nu_{k+1}$; the higher-order Cheeger inequality lower bounds that gap by a constant times $\rho_{\lfloor k/2\rfloor}^2$ up to logarithmic factors in $k$; a linear probe on the eigenvector rows, aggregated over augmentations, then misclassifies only the corresponding fraction of natural data.

## Depends on

None.

## Proof depends on

- [Eckart–Young, best-approximation form](../../../../Probability/linear-models-multivariate/principal-component-analysis/is-least-frobenius-sub-sq.md)

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, *Provable guarantees for self-supervised deep learning with spectral contrastive loss*, Advances in Neural Information Processing Systems 34 (2021), Lemma 3.2, Definitions 3.3–3.4, Assumptions 3.5–3.6 and Theorem 3.7. [https://proceedings.neurips.cc/paper_files/paper/2021/hash/27debb435021eb68b3965290b5e24c49-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2021/hash/27debb435021eb68b3965290b5e24c49-Abstract.html)
