# Anscombe's quartet: nearly equal summaries, different data

The standard univariate and linear-regression summary statistics of a bivariate sample do not determine the geometry of the point cloud. Anscombe's four 11-point datasets produce nearly the same classical summary statistics while displaying four markedly different scatterplots. Their unordered point clouds are pairwise distinct.

**Data.** Each set has `$n = 11$` pairs `$(x_i, y_i)$` (reproduced verbatim from R 4.2.3 `datasets::anscombe`). Observations are indexed by `$i = 0,\ldots,10$` in table order, and sets I–IV by `$k = 0,\ldots,3$`. The displayed decimal values are interpreted as exact real numbers. Sets I–III share `$x = (10, 8, 13, 9, 11, 14, 6, 4, 12, 7, 5)$`, with

- I:

$$
y = (8.04, 6.95, 7.58, 8.81, 8.33, 9.96, 7.24, 4.26, 10.84, 4.82, 5.68);
$$

- II:

$$
y = (9.14, 8.14, 8.74, 8.77, 9.26, 8.10, 6.13, 3.10, 9.13, 7.26, 4.74);
$$

- III:

$$
y = (7.46, 6.77, 12.74, 7.11, 7.81, 8.84, 6.08, 5.39, 8.15, 6.42, 5.73).
$$

Set IV has `$x = (8, 8, 8, 8, 8, 8, 8, 19, 8, 8, 8)$` and

$$
y = (6.58, 5.76, 7.71, 8.84, 8.47, 7.04, 5.25, 12.50, 5.56, 7.91, 6.89).
$$

**Statement.** Write `$\bar{x} = \frac{1}{n}\sum_i x_i$`, `$\bar{y} = \frac{1}{n}\sum_i y_i$`, `$S_{xx} = \sum_i (x_i - \bar{x})^2$`, `$S_{xy} = \sum_i (x_i - \bar{x})(y_i - \bar{y})$`, `$S_{yy} = \sum_i (y_i - \bar{y})^2$`, `$b = S_{xy}/S_{xx}$` and `$c = \bar{y} - b\bar{x}$` for the ordinary least-squares line `$y = c + bx$`, and `$r = S_{xy}/\sqrt{S_{xx} S_{yy}}$` for the sample correlation. Sample variances use `$s_x^2 = S_{xx}/10$` and `$s_y^2 = S_{yy}/10$`, the response standard deviation is `$s_y = \sqrt{s_y^2}$`, and `$R^2 = r^2$`. As reported by Anscombe (1973) and reproduced in the curated R `datasets` and `quartets` references, all four datasets share the following summary statistics, with explicit bounds here replacing the references' rounded response summaries:

- mean of `$x$`: `$9$`, and sample variance of `$x$`: `$11$`;
- mean of `$y$`: about `$7.5$`, specifically `$|\bar y - 7.5| \le 1/1000$`, and sample variance of `$y$`: `$4.12 \le s_y^2 \le 4.13$` (standard deviation about `$2.03$`, specifically `$|s_y - 2.03| \le 1/500$`; often quoted as variance `$4.125$`);
- ordinary least-squares regression line: approximately `$y = 3 + 0.5x$`, specifically `$|b - 0.5| \le 3/10000$` and `$|c - 3| \le 3/1000$`;
- sample correlation `$r$` of about `$0.816$`, specifically `$|r - 0.816| \le 3/5000$` (`$R^2$` of about `$0.67$`, specifically `$|r^2 - 0.67| \le 1/250$`).

**Geometric distinction (Anscombe 1973; Revell et al. 2018, Figure 1).** When plotted, the four sets exhibit distinct shapes: set I is a noisy linear cloud, set II lies nearly on a smooth concave parabola (up to the table's two-decimal rounding), set III lies nearly on a straight line apart from one outlier at `$(13, 12.74)$`, and set IV has ten points at `$x = 8$` and one high-leverage point at `$(19, 12.50)$`. The following quantitative surrogates make these descriptions precise for the tabulated data; their coefficients and tolerances are chosen here rather than quoted from the cited sources. In set I, every residual from `$3 + 0.5x$` has absolute value at most `$2$`, at least two distinct observations have residual at least `$1$`, at least two distinct observations have residual at most `$-1$`, and no real quadratic `$ax^2 + bx + c$` has absolute residual at most `$1/2$` at all eleven observations. Set II has absolute residual at most `$13/5000 = 0.0026$` from `$-0.1267x^2 + 2.7808x - 5.9955$`, whose leading coefficient is negative. In set III, every observation except `$i = 2$` has absolute residual at most `$3/200 = 0.015$` from `$4 + 0.345x$`; observation `$i = 2$` is `$(13,12.74)$` and has absolute residual `$851/200 = 4.255$` from this line. For set IV, define leverage by `$h_i = 1/11 + (x_i - \bar{x})^2/S_{xx}$`. Every observation except `$i = 7$` has `$x_i = 8$` and `$h_i = 1/10$`; observation `$i = 7$` is `$(19,12.50)$` and has `$h_i = 1$`.

## Expansion

Proof prerequisite not yet on its own page: specializing the linked orthogonal-projection theorem to the $n \times 2$ design matrix with columns $(1, \dots, 1)^\top$ and $x$ (nonconstant) yields $b = S_{xy}/S_{xx}$ and $c = \bar{y} - b\bar{x}$ via the normal equations.

Proof prerequisites:

- [Least-squares fitted values are the orthogonal projection onto the column space](../../../../Probability/linear-models-multivariate/ordinary-least-squares/fitted-values-are-the-orthogonal-projection.md)

## Sources

- F. J. Anscombe, "Graphs in statistical analysis", *The American Statistician* 27(1):17–21, 1973, [doi:10.1080/00031305.1973.10478966](https://doi.org/10.1080/00031305.1973.10478966): introduces the four 11-point datasets, their summary statistics, and their four scatterplot shapes.
- R Core Team, `datasets::anscombe` (R 4.2.3 release, [anscombe.R](https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/data/anscombe.R) and [anscombe.Rd](https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/man/anscombe.Rd)): curated reference copy of all 44 $(x_i, y_i)$ values with $n = 11$, mean of $y = 7.5$, and standard deviation $2.03$, citing E. R. Tufte, *The Visual Display of Quantitative Information*, Graphics Press, 1990 printing (first edition 1983), pp. 13–14, and Anscombe (1973).
- L. D'Agostino McGowan, *quartets: Datasets to Help Teach Statistics*, CRAN package manual version 0.1.1 (`anscombe_quartet`, [quartets.pdf](https://cran.r-project.org/web/packages/quartets/quartets.pdf)): quotes the rounded summaries (mean of $x$: $9$, variance of $x$: $11$, mean of $y$: $7.5$, variance of $y$: $4.125$, correlation $r$: $0.816$, regression line $y = 3 + 0.5x$, $R^2$: $0.67$).
- L. J. Revell, K. Schliep, E. Valderrama and J. E. Richardson, "Graphs in phylogenetic comparative analysis: Anscombe's quartet revisited", *Methods in Ecology and Evolution* 9(10):2145–2154, 2018, [doi:10.1111/2041-210X.13067](https://doi.org/10.1111/2041-210X.13067): Introduction and Figure 1 summarizing the four scatterplot patterns of Anscombe (1973).
