# Sparse models for optimal instruments and Lasso estimation

*IV model.* $y_i = d_i'\alpha_0 + \epsilon_i$ with $E[\epsilon_i \mid x_i] = 0$, where $d_i$ is a $k_d$-vector whose first $k_e$ entries are endogenous and $x_i$ is a vector of instruments. For a $k_d$-vector of instruments $A(x_i)$, the IV estimator is $\hat\alpha = (E_n[A(x_i)d_i'])^{-1}E_n[A(x_i)y_i]$, where $E_n$ is the sample average. The *optimal instrument* is $D(x_i) = E[d_i \mid x_i]$, with components $D_l(x_i) = E[d_{il} \mid x_i]$.

*First stage.* $d_{il} = D_l(x_i) + v_{il}$ with $E[v_{il} \mid x_i] = 0$, for $l = 1, \dots, k_e$. The $p$ technical instruments are $f_i = (f_1(x_i), \dots, f_p(x_i))'$, with $p$ possibly much larger than $n$.

*Condition AS (approximate sparsity).* $D_l(x_i) = f_i'\beta_{l0} + a_l(x_i)$, $l = 1, \dots, k_e$, with $k_e$ fixed, $\max_l \|\beta_{l0}\|_0 \le s = o(n)$ and $\max_l (E_n a_l(x_i)^2)^{1/2} \le c_s \lesssim_P \sqrt{s/n}$.

*Lasso and post-Lasso.* With $\hat Q_l(\beta) = E_n[(d_{il} - f_i'\beta)^2]$, the *Lasso* estimator is

$$
\hat\beta_{lL} \in \arg\min_{\beta \in \mathbb R^p} \hat Q_l(\beta) + \frac{\lambda}{n}\|\hat\Upsilon_l\beta\|_1,
$$

with penalty level $\lambda$ and diagonal penalty loadings $\hat\Upsilon_l$, whose ideal values are $\hat\gamma^0_{lj} = (E_n[f_{ij}^2v_{il}^2])^{1/2}$. The *post-Lasso* estimator minimizes $\hat Q_l(\beta)$ over $\beta$ supported in a set $\hat I_l$ containing the Lasso support $\hat T_l = \{j : \hat\beta_{lLj} \ne 0\}$. The estimated optimal instrument is $\hat D_l(x_i) = f_i'\hat\beta_l$.

*Moduli of the Gram matrix.* For $M = E_n[f_if_i']$, $C > 0$ and $T \subseteq \{1, \dots, p\}$, let

$$
\Delta_{C,T} = \{\delta \ne 0 : \|\delta_{T^c}\|_1 \le C\|\delta_T\|_1\}.
$$

The *restricted eigenvalue* is

$$
\kappa_C^2(M) = \min\{s\, \delta'M\delta / \|\delta_T\|_1^2 : \delta \in \Delta_{C,T},\ |T| \le s\}.
$$

With $\Delta(m) = \{\delta : \|\delta\|_0 \le m,\ \|\delta\|_2 = 1\}$, the *sparse eigenvalues* are $\phi_{\min}(m)(M) = \min_{\Delta(m)}\delta'M\delta$ and $\phi_{\max}(m)(M) = \max_{\Delta(m)}\delta'M\delta$. *Condition RE* bounds $\kappa_C(E_n[f_if_i'])$ away from zero, and *Condition SE* bounds $\phi_{\min}(Cs)$ and $\phi_{\max}(Cs)$ away from zero and infinity, each for every $C > 0$, with probability approaching one.

## Depends on

None.

## Proof depends on

None: this page defines objects.

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>: Sections 2.1–2.3 (the IV model, Condition AS, equations (2.3), (2.4) and (2.8)) and Section 3.1 (restricted and sparse eigenvalues, Conditions RE and SE).
