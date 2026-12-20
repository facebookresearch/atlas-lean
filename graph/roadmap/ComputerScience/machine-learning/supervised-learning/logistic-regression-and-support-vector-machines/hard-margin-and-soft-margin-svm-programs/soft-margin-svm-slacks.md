# Slack and hinge formulations of affine soft-margin SVM

Fix integers $d,m\ge 1$, a sample $((x_i,y_i))_{i=1}^m$ in $\mathbb R^d\times\{-1,1\}$ and $\lambda>0$. For $w\in\mathbb R^d$ and $b\in\mathbb R$ write $s_i=y_i(\langle w,x_i\rangle+b)$ for the signed scores. The soft-margin SVM program with slacks $\xi\in\mathbb R^m$ is

$$
\min_{w,b,\xi}\left(\lambda\|w\|_2^2+\frac1m\sum_{i=1}^m\xi_i\right)
\quad\text{subject to}\quad \xi_i\ge 0,\quad s_i\ge 1-\xi_i
\quad (1\le i\le m).
$$

A triple $(w,b,\xi)$ solves this program if and only if $(w,b)$ minimizes the regularized mean hinge loss

$$
\lambda\|w\|_2^2+\frac1m\sum_{i=1}^m\max\{0,1-s_i\}
$$

and $\xi_i=\max\{0,1-s_i\}$ for every $i$. The offset $b$ is not penalized.

## Depends on

None.

## Proof depends on

None.

## Background

- [Soft-margin support vector machine objective](../svm-objective.md): the same hinge terms and penalty, with a sum rather than a mean.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), §15.2, (15.4), (15.5) and Claim 15.5 with its proof, p. 207. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
