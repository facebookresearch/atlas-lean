# Learning algorithms with an example oracle and their running time

Let $c$ be a concept over an instance space $X_n$ and $\mathcal{D}$ a probability distribution on $X_n$. The *example oracle* $\mathrm{EX}(c, \mathcal{D})$ is a procedure that, on each call, returns a labeled example $(x, c(x))$ with $x$ drawn from $\mathcal{D}$, independently of all other calls, and that runs in unit time.

A *learning algorithm* is an algorithm, possibly randomized, that receives numerical inputs (such as an accuracy and a confidence parameter) and has access to $\mathrm{EX}(c, \mathcal{D})$ for an unknown target $c$ and an unknown distribution $\mathcal{D}$. Its running time is the number of basic operations it performs in a fixed abstract model of computation, such as a Turing machine, with each call to $\mathrm{EX}(c, \mathcal{D})$ counted as one operation. In particular, the running time bounds the number of examples the algorithm draws. When instances or representations involve real numbers, the model stores a single real number in a single memory location and charges one unit of time for each basic arithmetic operation (addition, multiplication or division) on two real numbers.

Running times are analyzed asymptotically, ignoring constant factors, so that the analysis does not depend on the machine that implements the abstract model.

## Depends on

None.

## Proof depends on

None.

## Background

- [Probabilistic polynomial-time Turing machines](../../../cryptography/security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md): a precise machine model for randomized algorithms and their running time.

## Sources

- M. J. Kearns and U. V. Vazirani, *An Introduction to Computational Learning Theory*, MIT Press, 1994, Section 1.2.1, pp. 9–12: the oracle $\mathrm{EX}(c, \mathcal{D})$, which runs in unit time; the remark that the number of calls to it is bounded by the running time; learning algorithms with internal randomization; and the model of computation for real numbers.
- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 8.1 and Section 8.1.1 (an underlying abstract machine, usually a Turing machine or a Turing machine over the reals, with running time measured by the number of operations, asymptotically and ignoring constant factors). <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
