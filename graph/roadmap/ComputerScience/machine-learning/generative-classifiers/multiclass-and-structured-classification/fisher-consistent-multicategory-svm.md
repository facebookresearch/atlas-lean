# Fisher consistency of the Lee-Lin-Wahba multicategory SVM

The Lee–Lin–Wahba multicategory SVM, with a sum-to-zero constraint and a hinge penalty on the wrong classes, has population minimizer pointing to the Bayes class, so it is Fisher consistent.

**Theorem (Lee–Lin–Wahba).** Let $(X,Y)\in\mathcal X\times\{1,\dots,K\}$, $K\ge2$, with posteriors $p_j(x)=\mathbb P(Y=j\mid X=x)$. For $f=(f_1,\dots,f_K):\mathcal X\to\mathbb R^K$ with $\sum_jf_j(x)=0$ consider the loss

$$
\ell(f(x),y)=\sum_{j\ne y}\Big(f_j(x)+\frac{1}{K-1}\Big)_+.
$$

Then for each $x$ with a unique maximizer $j^*(x)=\arg\max_jp_j(x)$, the minimizer of the conditional risk $\sum_yp_y(x)\ell(f(x),y)$ subject to $\sum_jf_j=0$ is

$$
f_j^*(x)=1\ \ (j=j^*(x)),\qquad f_j^*(x)=-\frac{1}{K-1}\ \ (j\ne j^*(x)).
$$

Hence the classifier $\arg\max_jf_j^*(x)$ is the Bayes rule, and the multicategory SVM is Fisher consistent. For $K=2$ the loss reduces to the binary hinge loss.

## Expansion

Reduce the conditional problem to a linear program in $f(x)$ over the hyperplane $\sum_jf_j=0$ with the box constraint $f_j\ge-1/(K-1)$ that is without loss of generality at an optimum. Show that an optimal solution puts all positive mass on the coordinate with the largest posterior by an exchange argument. Verify the binary case by substitution $f_1=-f_2$.

## Depends on

- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)
- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Proof depends on

- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)
- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Sources

- Y. Lee, Y. Lin and G. Wahba, *Multicategory support vector machines: theory and application to the classification of microarray data and satellite radiance data*, Journal of the American Statistical Association 99(465) (2004), Section 2 (the multicategory SVM and its population minimizer). <https://doi.org/10.1198/016214504000000098>
