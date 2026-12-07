# Anscombe's quartet: nearly equal summaries, different data

The standard univariate and linear-regression summary statistics of a bivariate sample do not determine the geometry of the point cloud. Anscombe's four 11-point datasets produce nearly the same classical summary statistics while displaying four markedly different scatterplots.

**Data.** Each set has $n = 11$ pairs $(x_i, y_i)$ (reproduced verbatim from R 4.2.3 `datasets::anscombe`). Sets I–III share $x = (10, 8, 13, 9, 11, 14, 6, 4, 12, 7, 5)$, with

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

Set IV has $x = (8, 8, 8, 8, 8, 8, 8, 19, 8, 8, 8)$ and

$$
y = (6.58, 5.76, 7.71, 8.84, 8.47, 7.04, 5.25, 12.50, 5.56, 7.91, 6.89).
$$

**Statement.** Write $\bar{x} = \frac{1}{n}\sum_i x_i$, $\bar{y} = \frac{1}{n}\sum_i y_i$, $S_{xx} = \sum_i (x_i - \bar{x})^2$, $S_{xy} = \sum_i (x_i - \bar{x})(y_i - \bar{y})$, $S_{yy} = \sum_i (y_i - \bar{y})^2$, $b = S_{xy}/S_{xx}$ and $c = \bar{y} - b\bar{x}$ for the ordinary least-squares line $y = c + bx$, and $r = S_{xy}/\sqrt{S_{xx} S_{yy}}$ for the sample correlation. As reported by Anscombe (1973) and reproduced in the curated R `datasets` and `quartets` references, all four datasets share the following summary statistics:

- mean of $x$: $9$, and sample variance of $x$: $11$;
- mean of $y$: about $7.5$, and sample variance of $y$: about $4.12$–$4.13$ (standard deviation about $2.03$, often quoted as variance $4.125$);
- ordinary least-squares regression line: approximately $y = 3 + 0.5x$;
- sample correlation $r$ of about $0.816$ ($R^2$ of about $0.67$).

**Geometric distinction (Anscombe 1973; Revell et al. 2018, Figure 1).** When plotted, the four sets exhibit distinct shapes: set I is a noisy linear cloud, set II lies nearly on a smooth concave parabola (up to the table's two-decimal rounding), set III lies nearly on a straight line apart from one outlier at $(13, 12.74)$, and set IV has ten points at $x = 8$ and one high-leverage point at $(19, 12.50)$.

## Depends on

None.

## Proof depends on

- [Least-squares fitted values are the orthogonal projection onto the column space](../../../../Probability/linear-models-multivariate/ordinary-least-squares/fitted-values-are-the-orthogonal-projection.md)

## Expansion

Proof prerequisite not yet on its own page: specializing the linked orthogonal-projection theorem to the $n \times 2$ design matrix with columns $(1, \dots, 1)^\top$ and $x$ (nonconstant) yields $b = S_{xy}/S_{xx}$ and $c = \bar{y} - b\bar{x}$ via the normal equations.

## Sources

- F. J. Anscombe, "Graphs in statistical analysis", *The American Statistician* 27(1):17–21, 1973, [doi:10.1080/00031305.1973.10478966](https://doi.org/10.1080/00031305.1973.10478966): introduces the four 11-point datasets, their summary statistics, and their four scatterplot shapes.
- R Core Team, `datasets::anscombe` (R 4.2.3 release, [anscombe.R](https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/data/anscombe.R) and [anscombe.Rd](https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/man/anscombe.Rd)): curated reference copy of all 44 $(x_i, y_i)$ values with $n = 11$, mean of $y = 7.5$, and standard deviation $2.03$, citing E. R. Tufte, *The Visual Display of Quantitative Information*, Graphics Press, 1990 printing (first edition 1983), pp. 13–14, and Anscombe (1973).
- L. D'Agostino McGowan, *quartets: Datasets to Help Teach Statistics*, CRAN package manual version 0.1.1 (`anscombe_quartet`, [quartets.pdf](https://cran.r-project.org/web/packages/quartets/quartets.pdf)): quotes the rounded summaries (mean of $x$: $9$, variance of $x$: $11$, mean of $y$: $7.5$, variance of $y$: $4.125$, correlation $r$: $0.816$, regression line $y = 3 + 0.5x$, $R^2$: $0.67$).
- L. J. Revell, K. Schliep, E. Valderrama and J. E. Richardson, "Graphs in phylogenetic comparative analysis: Anscombe's quartet revisited", *Methods in Ecology and Evolution* 9(10):2145–2154, 2018, [doi:10.1111/2041-210X.13067](https://doi.org/10.1111/2041-210X.13067): Introduction and Figure 1 summarizing the four scatterplot patterns of Anscombe (1973).
