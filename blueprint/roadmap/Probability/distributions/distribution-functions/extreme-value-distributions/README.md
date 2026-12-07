# Extreme-value distributions

A sample of ten readings and a sample of ten thousand can have the same parent distribution but very different maxima. These three lessons ask what is exact for a fixed sample, what survives a change of scale, and what can be inferred from a high threshold.

**Before starting.** You need a first course in probability: [cumulative distribution functions](../properties-of-distribution-functions/distribution-function-properties.md), [mutual independence](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md), conditional probability, and the elementary exponential limit $(1+t/n)^n\to e^t$ for fixed real $t$. No density estimation or measure theory is required.

## Three lessons

### 1. Count the ways to stay below a cutoff

Turn “the maximum is at most $t$” into an intersection. Find the step that fails if a second observation just copies the first. Then change the cutoff as the sample grows.

- [The exact law of a sample maximum](iid-maximum.md)

### 2. Find the scale on which maxima vary

Use one shape convention to read the support of a limit. In the worked capstone, derive the entire finite-sample distribution for exponential observations before taking a limit. Then try uniform observations: what replaces $\log n$ when the parent has an upper endpoint at one?

- [Three types of normalized maxima](gev-types.md)
- [Maximum domain of attraction](maxima-attraction.md)
- [A moving cutoff for an IID maximum](maxima-tail-criterion.md)
- [Worked capstone: the exponential maximum and its Gumbel limit](maxima-exponential-cdf.md)
- [Bounded contrast: the uniform endpoint limit](maxima-uniform-limit.md)

### 3. Choose what to retain

Return to the exponential example: above a fixed threshold its excess law is exact, but its finite block maximum is not Gumbel. Interpret a return level in units of blocks, not observations.

- [Block maxima or threshold excesses?](threshold-excesses.md)
- [Extracting block maxima and strict threshold excesses](threshold-scan.md)
- [Generalized Pareto distribution function](threshold-gpd.md)
- [Exact threshold stability of a generalized Pareto law](threshold-stability.md)
- [From an excess CDF to an exact block tail](threshold-to-block.md)
- [Computing a return level from a GEV block model](gev-return-level.md)

## Scope and further reading

[McGill's Winter 2019 course outline](https://horizon.mcgill.ca/pban1/bwckschd.p_disp_syllabus?crn_in=18898&term_in=201901), Target Syllabus, Parts I–II, pairs block maxima with threshold exceedances before discussing return levels. This module takes that univariate route. [Southern Denmark's ST803](https://odin.sdu.dk/sitecore/index.php?a=fagbesk&id=139128&lang=en&listid=), Expected learning outcome and Content, goes further into second-order tail conditions, estimation and regression. Those topics, multivariate extremes and a proof of the classification theorem are not prerequisites or assignments here. Each lesson cites the mathematical reading separately.

- [Generalized extreme-value distribution function](generalized-extreme-value-distribution.md)
