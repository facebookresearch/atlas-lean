# Anscombe's quartet: nearly equal summaries, different data

The standard univariate and linear-regression summary statistics of a bivariate sample do not determine the geometry of the point cloud. Anscombe's four 11-point datasets exhibit markedly different shapes while sharing the same summary statistics to the decimal precision reported below.

**Data.** Each set has $n = 11$ pairs $(x_i, y_i)$. Sets I–III share $x = (10, 8, 13, 9, 11, 14, 6, 4, 12, 7, 5)$, with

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

**Statement.** Write $\bar{x} = \frac{1}{n}\sum_i x_i$, $\bar{y} = \frac{1}{n}\sum_i y_i$, $S_{xx} = \sum_i (x_i - \bar{x})^2$, $S_{xy} = \sum_i (x_i - \bar{x})(y_i - \bar{y})$, $S_{yy} = \sum_i (y_i - \bar{y})^2$, $b = S_{xy}/S_{xx}$ and $c = \bar{y} - b\bar{x}$ for the ordinary least-squares line $y = c + bx$, and $r = S_{xy}/\sqrt{S_{xx} S_{yy}}$ for the sample correlation. For each of the four sets:

1. $\bar{x} = 9$ and $S_{xx} = 110$ exactly, so the sample variance $S_{xx}/(n - 1)$ is exactly $11$;
2. $7.5 \le \bar{y} \le 7.501$;
3. $0.4997 \le b \le 0.5001$ and $3.000 \le c \le 3.003$;
4. $0.8162 \le r \le 0.8166$ (equivalently $0.6662 \le r^2 \le 0.6668$).

Thus, to the rounded precision reported by Anscombe, all four sets have $\bar{x} = 9$, $\bar{y} = 7.5$, regression line $y = 3 + 0.5x$, $S_{xx} = 110$, and correlation $r \approx 0.82$.

**Proof.** All four sets consist of exact rational numbers with denominator at most $100$, so parts 1–4 hold by direct finite rational arithmetic (with part 4 checked via $r > 0$ and the rational ratio $r^2 = S_{xy}^2 / (S_{xx} S_{yy})$). The least-squares slope $b = S_{xy}/S_{xx}$ and intercept $c = \bar{y} - b\bar{x}$ for an intercept-plus-nonconstant-regressor design follow from the orthogonal-projection characterization of ordinary least squares.

**Geometric distinction.** Set I is a noisy linear cloud, set II lies on a smooth concave parabola, set III is collinear apart from one outlier at $(13, 12.74)$, and set IV has ten points on $x = 8$ and one high-leverage point at $(19, 12.50)$; removing that single point makes $x$ constant, so the least-squares slope is no longer uniquely identifiable.

## Depends on

None.

## Proof depends on

- [Least-squares fitted values are the orthogonal projection onto the column space](../../../../Probability/linear-models-multivariate/ordinary-least-squares/fitted-values-are-the-orthogonal-projection.md)

## Expansion

Proof prerequisite not yet on its own page: specializing the linked orthogonal-projection theorem to the $n \times 2$ design matrix with columns $(1, \dots, 1)^\top$ and $x$ (nonconstant) yields $b = S_{xy}/S_{xx}$ and $c = \bar{y} - b\bar{x}$ via the normal equations.

Exact rational summaries computed directly from the table:
- Set I: $\bar{y} = 8251/1100$, $S_{xy} = 5501/100$, $b = 5501/11000$, $c = 33001/11000$, $S_{yy} = 1134999/27500$.
- Set II: $\bar{y} = 8251/1100$, $S_{xy} = 55$, $b = 1/2$, $c = 3301/1100$, $S_{yy} = 567549/13750$.
- Set III: $\bar{y} = 15/2$, $S_{xy} = 5497/100$, $b = 5497/11000$, $c = 33027/11000$, $S_{yy} = 206131/5000$.
- Set IV: $\bar{y} = 8251/1100$, $S_{xy} = 5499/100$, $b = 5499/11000$, $c = 33019/11000$, $S_{yy} = 2267787/55000$.

## Sources

- F. J. Anscombe, "Graphs in statistical analysis", *The American Statistician* 27(1):17–21, 1973, [doi:10.1080/00031305.1973.10478966](https://doi.org/10.1080/00031305.1973.10478966): introduces the four 11-point datasets and their common rounded regression summaries.
- E. R. Tufte, *The Visual Display of Quantitative Information*, Graphics Press, 1983 (pp. 13–14), and R Core Team, `datasets::anscombe` (R 4.2.3 release, [src/library/datasets/data/anscombe.R](https://svn.r-project.org/R/tags/R-4-2-3/src/library/datasets/data/anscombe.R)): curated reference copy of all 44 $(x_i, y_i)$ values reproducing Anscombe's table (cross-checked identically against University of Kent, NUS IT5006, and Yale Stat 101 / Moore–McCabe Table 2.10 course notes).
