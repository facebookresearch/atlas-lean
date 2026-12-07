# Nu-support vector regression deconvolution of cell-type fractions

Let $G \ge 1$ marker genes and $K$ cell types be fixed, and let $C > 0$. A signature matrix $B \in \mathbb{R}^{G \times K}$ holds in column $k$ the reference expression of cell type $k$, so that a fraction vector $p \in \mathbb{R}^K$ reconstructs a mixture as $Bp$, and $m \in \mathbb{R}^G$ is a bulk expression profile.

**Standardization.** For $x \in \mathbb{R}^n$ with mean $\mu = \frac1n \sum_j x_j$, let $s = \sqrt{\sum_j (x_j - \mu)^2 / (n - 1)}$ and $Z(x)_i = (x_i - \mu)/s$, with $Z(x) = 0$ when $s = 0$ (as for $n = 1$). Put $y = Z(m)$, standardized across the $G$ genes, and $X = Z(B)$, standardized over all $GK$ entries of $B$ at once, with one common mean and deviation rather than one per column.

**Fits.** For each $\nu \in \{1/4, 1/2, 3/4\}$, let $(w, b, \varepsilon)$, with $w \in \mathbb{R}^K$, $b \in \mathbb{R}$ and $\varepsilon \ge 0$, minimize

$$\frac{1}{2}\sum_{k=1}^{K} w_k^2 + C\nu\varepsilon + \frac{C}{G}\sum_{g=1}^{G} \max\bigl(|y_g - (Xw)_g - b| - \varepsilon,\ 0\bigr),$$

and put $s_\nu = \sum_k \max(w_k, 0)$. A fit with $s_\nu = 0$ is discarded; otherwise its fractions are $p_k = \max(w_k, 0)/s_\nu$.

**Estimate.** Among the fits not discarded, the estimate is the $p$ that minimizes the residual sum of squares $\sum_{g=1}^{G} (y_g - (Xp)_g)^2$ on the standardized data, equivalently its root mean squared error, taking the first such fit in the order $\nu = 1/4, 1/2, 3/4$ when several do; the intercept $b$ is not part of the fractions or of the reconstruction $Xp$. If every fit is discarded, there is no estimate.

## Remarks

**Mixture model.** A bulk mixture profile is modelled as $m = Bf + \text{noise}$ with $f \in \mathbb{R}^K$, $f_k \ge 0$, all expression in non-logarithmic (linear) space; with more marker genes than cell types, $G > K$, this is an overdetermined linear system in the unknown cell-type weights $f$. The stability of the system to perturbations of $m$ is measured by the 2-norm condition number $\kappa_2(B) = \sigma_{\max}(B) / \sigma_{\min}(B)$, and marker genes are chosen so that $\kappa_2(B)$ is small.

Every minimizer of the objective has the same $w$, so the estimate does not depend on the choice of $b$ and $\varepsilon$ ([Deconvolve eq select Fractions](deconvolve-eq-select-fractions.md)). A constant profile $m$, or a signature whose entries are all equal, standardizes to zero and has no estimate ([Deconvolve eq none of constant](deconvolve-eq-none-of-constant.md)).

The objective is that of linear-kernel $\nu$-support vector regression with the genes as observations, response $y_g$ and predictor vector the row $g$ of $X$; it is equivalent to minimizing $\frac{1}{2}\lVert w \rVert_2^2 + C\bigl(\nu \varepsilon + \frac{1}{G}\sum_g (\xi_g + \xi_g^*)\bigr)$ subject to $y_g - ((Xw)_g + b) \le \varepsilon + \xi_g$, $((Xw)_g + b) - y_g \le \varepsilon + \xi_g^*$ and $\xi_g, \xi_g^* \ge 0$. The loss is the linear $\varepsilon$-insensitive loss: genes fitted within the tube of half-width $\varepsilon$ cost nothing, and the remaining genes (the support vectors) alone determine $w$. Setting negative coefficients to $0$ and renormalizing the rest to sum to $1$ gives relative (not absolute) fractions.

The parameter $\nu$ is an upper bound on the fraction of genes lying outside the tube and a lower
bound on the fraction of support vectors (the $\nu$-property of Schölkopf et al.), so larger $\nu$
gives a narrower tube and more genes used. Because the shift and scale of $B$ are common to all predictors, they rescale every coefficient by
the same factor (the shift is absorbed by the intercept $b$ when $\sum_k f_k = 1$), so the renormalized $p$
still targets $f$; standardizing each predictor separately would instead weight $f_k$ by the
standard deviation of column $k$ of $B$. Two features make the estimator robust for deconvolution.
The linear loss grows more slowly than the squared loss of least squares, so genes that the linear
mixture fits badly (noise, or cell types absent from $B$) have bounded influence, and the
support-vector selection acts as a second, adaptive round of gene selection within the signature.
The ridge-type $L_2$ penalty $\frac{1}{2}\lVert w \rVert_2^2$ shrinks the weights of highly correlated
predictors toward each other, which counters the multicollinearity of closely related cell types.

## Sources

- A. M. Newman, C. L. Liu, M. R. Green, A. J. Gentles, W. Feng, Y. Xu, C. D. Hoang, M. Diehn,
  A. A. Alizadeh, "Robust enumeration of cell subsets from tissue expression profiles", Nature
  Methods 12 (2015) 453-457, Online Methods, "Deconvolution model", "Signature matrix" and
  "Support vector regression (SVR)", <https://doi.org/10.1038/nmeth.3337> (PMC4739640), and the
  authors' CIBERSORT R script v1.02 (whole-matrix standardization of $B$, linear-kernel
  $\nu$-regression without per-column scaling).
- B. Schölkopf, A. J. Smola, R. C. Williamson, P. L. Bartlett, "New support vector algorithms",
  Neural Computation 12 (2000) 1207-1245, <https://doi.org/10.1162/089976600300015565>.
