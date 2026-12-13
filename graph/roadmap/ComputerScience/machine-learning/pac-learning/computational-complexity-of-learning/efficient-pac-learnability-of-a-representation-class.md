# Efficient PAC learnability of a representation class

Let $C = \bigcup_{n \ge 1} C_n$ and $\mathcal{H} = \bigcup_{n \ge 1} \mathcal{H}_n$ be [representation classes](representation-schemes-and-representation-size.md) over $X = \bigcup_{n \ge 1} X_n$, where $X_n$ is $\{0, 1\}^n$ or $\mathbb{R}^n$, such that every concept of $C_n$ has a representation in $\mathcal{H}_n$. For a target $c \in C_n$ and a distribution $\mathcal{D}$ on $X_n$, the error of a hypothesis $h$ is its [true error](../occam-bound-for-consistent-learners/true-error.md) against $c$, $\mathrm{error}(h) = \Pr_{x \sim \mathcal{D}}[h(x) \ne c(x)]$.

$C$ is *efficiently PAC learnable using* $\mathcal{H}$ if there are a [learning algorithm](learning-algorithms-with-an-example-oracle.md) $L$ and a polynomial $p$ with the following property. For every $n \ge 1$, every target concept $c \in C_n$ that has a representation under the scheme of $C$, every distribution $\mathcal{D}$ on $X_n$, and all $0 < \varepsilon < 1/2$ and $0 < \delta < 1/2$: if $L$ is given the inputs $\varepsilon$, $\delta$ and $\mathrm{size}(c)$ and access to the example oracle $\mathrm{EX}(c, \mathcal{D})$, then

- with probability at least $1 - \delta$, over the examples drawn and the internal randomization of $L$, it outputs a string $\sigma$ that is a representation under the scheme $\mathcal{R}_{\mathcal{H}}$ of $\mathcal{H}$ of a hypothesis $h = \mathcal{R}_{\mathcal{H}}(\sigma) \in \mathcal{H}_n$ with $\mathrm{error}(h) \le \varepsilon$, and
- it runs in time at most $p(n, \mathrm{size}(c), 1/\varepsilon, 1/\delta)$.

The dimension $n$ is not an input, since it is implicit in the examples. The time allowed depends on $\mathrm{size}(c)$, the size of the smallest representation of the target concept.

$C$ is *efficiently PAC learnable* if it is efficiently PAC learnable using some [polynomially evaluatable](polynomially-evaluatable-representation-classes.md) representation class $\mathcal{H}$, so that the output hypotheses can be evaluated in polynomial time. Learning $C$ using $C$ itself, where the output hypotheses lie in the target class, is *proper* learning; learning it using a larger hypothesis class is *improper*, or representation-independent, learning.

## Depends on

- [Representation schemes and representation size](representation-schemes-and-representation-size.md)
- [Learning algorithms with an example oracle and their running time](learning-algorithms-with-an-example-oracle.md)
- [Polynomially evaluatable representation classes](polynomially-evaluatable-representation-classes.md)
- [True error against a target labelling](../occam-bound-for-consistent-learners/true-error.md)

## Proof depends on

None.

## Sources

- M. J. Kearns and U. V. Vazirani, *An Introduction to Computational Learning Theory*, MIT Press, 1994, Section 1.2.1, p. 9 (the error of a hypothesis) and Definition 1, p. 10 (PAC learnability, efficient when the running time is polynomial in $1/\varepsilon$ and $1/\delta$); Section 1.2.2, Definition 2, p. 15 (time polynomial in $n$ and $\mathrm{size}(c)$, with $\mathrm{size}(c)$ given as an input and $n$ implicit in the examples); Section 1.5, Definition 4, p. 25 (PAC learnability using a hypothesis class $\mathcal{H}$, assumed at least as expressive as $C$, so that every function in $C$ has a representation in $\mathcal{H}$), and Definition 5 and the convention that follows it, p. 26 (efficient PAC learnability using some polynomially evaluatable hypothesis class).
- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 3.2.2, Remark 3.2, p. 49 (proper versus representation-independent, or improper, learning). <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- L. Pitt and L. G. Valiant, "Computational limitations on learning from examples", *J. ACM* 35(4) (1988), 965–984, Definitions 1.1 and 1.2: learnability of a class of programs by itself, and by another class of programs.
- L. G. Valiant, "A theory of the learnable", *Communications of the ACM* 27(11) (1984), 1134–1142, Section 3: learnability with a learning protocol, in time polynomial in an adjustable parameter, in the size of the program to be learned and in the number of variables. <http://web.mit.edu/6.435/www/Valiant84.pdf>
