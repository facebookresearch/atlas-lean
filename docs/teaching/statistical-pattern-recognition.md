# Statistical pattern recognition: from a feature vector to a decision

A simulator draws two kinds of tile: striped ($Y=1$) and plain ($Y=0$). It supplies the true label on training and test records, but a sorter seeing a new tile gets only its noisy brightness measurements $x$. Should it use the striped bin whenever stripes are more likely than not? The answer depends on what a wrong sort costs.

This upper-division route assumes conditional probability, expectation, logarithms and elementary linear algebra. [Tel Aviv University's *Pattern Recognition*, course plan and requirements](https://www.math.tau.ac.il/~brail/pr_course/) places discriminants and error-rate estimation at third-year undergraduate or graduate level. [Amrita's *Pattern Recognition*, outcome CO1 and syllabus](https://www.amrita.edu/course/pattern-recognition-3/) pairs Bayesian decisions with minimum-error classification and normal-density discriminants. These establish the scope; the sections linked below supply the mathematics. The posterior here is over a **tile's label**, not model parameters. The output is one decision per tile, not a decoded sequence.

## 1. What is known before and after measuring a tile?

A **feature vector** $x$ records measurements available before sorting; the **class label** says what the simulator drew. Let $\pi_j=P(Y=j)>0$ be the class prior, with $\pi_0+\pi_1=1$. The class-conditional mass or density $f_j(x)$ describes measurements *among class $j$ tiles*. It answers the reverse question from the one the sorter asks. For densities use the same reference measure for both classes. Wherever the mixture mass or density is positive, Bayes' rule gives

$$
p(x)=P(Y=1\mid X=x)=\frac{\pi_1 f_1(x)}{\pi_0 f_0(x)+\pi_1 f_1(x)}.
$$

For a density this is a version of the posterior, not conditioning by dividing by the probability of the singleton $\{x\}$. Read [Bayes' rule in the discrete case](../../blueprint/roadmap/ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior-apply-singleton.md), then [posterior argmax and minimum 0–1 risk](../../blueprint/roadmap/ComputerScience/machine-learning/supervised-learning/bayes-classifier/avg-risk-le.md). **Proved in Lean:** under the latter article's hypotheses no randomized classifier has smaller average 0–1 risk than a measurable posterior argmax. That is an error guarantee for the true distribution, not a guarantee about a fitted score. See also [UC San Diego, CSE 190, lecture 4](https://cseweb.ucsd.edu/classes/wi10/cse190/lec4.pdf), “Key Probabilities” and “Classifiers, Discriminant Functions and Decision Surfaces.”

## 2. Two ways to fit a score

A discriminant is a score used to rank candidate classes. With positive joint densities the equal-cost decision can compare $g_j(x)=\log\pi_j+\log f_j(x)$, because taking logs and dropping a class-independent term preserves the ordering. Neither $g_j$ nor its difference is itself a probability.

- **Generative: linear discriminant analysis (LDA).** Model brightness given class as Gaussian with a separate mean for each class and a common positive-definite covariance. Fit class frequencies, class means and a pooled within-class covariance on training data; the unregularized inverse needs a nonsingular estimate. Normalizing the two joint densities gives an estimated posterior. The [Gaussian discriminant comparison](../../blueprint/roadmap/ComputerScience/machine-learning/generative-classifiers/gaussian-discriminant-analysis/joint-le-joint-iff.md) and [softmax posterior identity](../../blueprint/roadmap/ComputerScience/machine-learning/generative-classifiers/gaussian-discriminant-analysis/posterior-eq-softmax.md) are proved **under the model**. See [scikit-learn 1.5.2, “Mathematical formulation of the LDA and QDA classifiers”](https://scikit-learn.org/1.5/modules/lda_qda.html#mathematical-formulation-of-the-lda-and-qda-classifiers).
- **Discriminative baseline: logistic regression.** Fit $q(x)=\sigma(b+w^\top x)$ directly to the training labels, where $\sigma(z)=1/(1+e^{-z})$. It needs no Gaussian model of brightness within each class. The [logistic training objective](../../blueprint/roadmap/ComputerScience/machine-learning/supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll-eq-neg-log-likelihood.md) is proved to equal the negative conditional log-likelihood for binary labels. This does not prove its probabilities are calibrated. See [scikit-learn 1.5.2, “Logistic regression”](https://scikit-learn.org/1.5/modules/linear_model.html#logistic-regression).

## 3. Worked capstone: which bin, at what cost?

At one feature vector the simulator **stipulates** $p=0.4=2/5$; this is not an estimate from either fit. A correct sort costs zero, sending a plain tile to the striped bin costs 2 units (false positive), and sending a striped tile to the plain bin costs 5 (false negative). Weight each mistake by the probability of the truth that would make it a mistake:

| Decision | Conditional probability of error | Conditional expected loss |
|---|---:|---:|
| Striped (1) | $1-p=3/5$ | $2(1-p)=6/5$ |
| Plain (0) | $p=2/5$ | $5p=2$ |

**Choose striped.** It is more likely to be wrong, but cheaper in expectation. For any $p$, decision 1 is optimal when $2(1-p)\le 5p$, equivalently $p\ge 2/7$. At $p=2/7$ both decisions cost $10/7$ in expectation; fix a tie convention, say decision 1. With equal unit costs the comparison is instead $1-p\le p$: the threshold is $1/2$, and the same tile goes to the **plain** bin. The distribution did not change; the objective did.

[Elkan, *The Foundations of Cost-Sensitive Learning* (2001), §§1 and 1.3, eqs. (1)–(2)](https://sci2s.ugr.es/keel/pdf/specific/congreso/rescale.pdf) gives the general conditional-risk rule and its tie. The [proved unequal-cost Bayes rule](../../blueprint/roadmap/Probability/bayesian-statistics/decision-theory/binary-unequal-cost-bayes-adapter/bayes-rule-for-binary-classification.md) compares prior-weighted densities; dividing by their positive sum gives this posterior comparison. Its cost indices are **decision, truth**; the confusion counts below are **truth, decision**.

## 4. Does the score deserve the threshold?

Separate three jobs **before fitting anything**. Fit preprocessing and both classifiers on training records. If learning a map from scores to probabilities, fit it on separate calibration records (or out-of-fold predictions), not on the scores that trained the classifier. Choose the model and any tuning settings using development data. Freeze the entire rule, including the tie convention, before opening an independent test set representative of the deployment generator. Apply the frozen preprocessing to the test features; do not refit it there. See [“How to avoid data leakage”](https://scikit-learn.org/1.5/common_pitfalls.html#how-to-avoid-data-leakage) and [“Calibration curves”](https://scikit-learn.org/1.5/modules/calibration.html#calibration-curves).

For a probability score $S$, population calibration means $P(Y=1\mid S)=S$ almost surely. On held-out records, compare the **mean reported probability** with the **observed striped fraction** in each nonempty score bin; report bin sizes, since a handful of tiles gives noisy fractions. Calibration makes the threshold optimal among rules using that score, not necessarily among rules using the full feature vector: a constant score equal to the class prior is calibrated but discards brightness entirely.

**Limiting case.** Suppose the display reports $s=p^2$. It ranks tiles exactly as $p$ does. Yet on the capstone tile it shows $4/25$, below $2/7$, and the unadjusted threshold selects the more expensive action. If this transformation is known, the equivalent score cutoff is $(2/7)^2=4/49$; otherwise estimate the score-to-probability relation on representative data. A change in the prevalence of stripes can also invalidate the old probabilities even with unchanged class-conditional brightness laws (Elkan, §3). A hard-label confusion matrix cannot diagnose this: it has discarded the scores.

### Check the two rules on fresh tiles

For a reproducible one-feature exercise, take class-0 training readings $(-3,-2,-1,0,1)$ and class-1 readings $(-1,0,1,2,3)$. The fitted LDA means are $-1,1$, its class priors are equal, and its pooled maximum-likelihood variance is $2$, so $q_{\rm LDA}(x)=\sigma(x)$. Unpenalized logistic regression with an intercept gives $q_{\rm log}(x)\simeq\sigma(0.93653x)$: the symmetric data give intercept zero; solve $\sum_i x_i(\sigma(wx_i)-y_i)=0$ for the slope. Use the raw fitted probabilities for this exercise; neither fit has been calibrated or selected on the test tiles.

Freeze the $2/7$ cutoff and send ties to bin 1. Here are six *different records*, listed as (brightness, truth): $(-2,0),(-0.95,0),(-0.94,1),(-0.85,0),(0.5,1),(2,1)$. The first model switches bins at $x=\log(2/5)\simeq-0.9163$; the second switches at about $-0.9784$. Check the two readings between those cutoffs before counting:

| Fixed rule | True plain: (TN, FP) | True striped: (FN, TP) | Error rate | Mean decision loss |
|---|---:|---:|---:|---:|
| LDA | (2, 1) | (1, 2) | $2/6$ | $(2+5)/6=7/6$ |
| Logistic | (1, 2) | (0, 3) | $2/6$ | $(4+0)/6=2/3$ |

The [confusion-matrix loss identity](../../blueprint/roadmap/ComputerScience/machine-learning/supervised-learning/bayes-classifier/error-and-cost-from-confusion-counts.md) is a **planned Blueprint article**, not a new Lean proof. The two sample error rates agree; the sample losses do not. Six constructed cases show how to evaluate a frozen rule, not that logistic regression wins on a population. [Hardt and Recht, “Generalization gap”](https://mlstory.org/generalization.html#generalization-gap), distinguishes the sample mean from the expected loss on a new draw.

Finally, distinguish **estimating probabilities** from **paying for bad decisions**. Obtaining labels, fitting a density or regression, and holding out enough calibration tiles consume data and computation even if the two rules always choose the same bin. Estimation error has a separate statistical consequence: it can move an estimate across the cutoff. On the stipulated tile that wrong switch adds $2-6/5=4/5$ units of conditional loss; changing a probability estimate without changing the action adds no decision loss there. Neither quantity is the price of acquiring one more labelled tile.
