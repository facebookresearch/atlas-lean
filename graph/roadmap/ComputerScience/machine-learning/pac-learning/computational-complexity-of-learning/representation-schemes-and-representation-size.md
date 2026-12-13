# Representation schemes and representation size

For $n \ge 1$ let the instance space $X_n$ be either $\{0, 1\}^n$ or the $n$-dimensional Euclidean space $\mathbb{R}^n$, and let $X = \bigcup_{n \ge 1} X_n$. A *concept* over $X_n$ is a function $c : X_n \to \{0, 1\}$, equivalently the set of its positive examples $\{x \in X_n : c(x) = 1\}$, and a *concept class* $C_n$ over $X_n$ is a set of concepts over $X_n$.

A *representation scheme* for $C_n$ is a function $\mathcal{R} : \Sigma^* \to C_n$, where $\Sigma$ is a finite alphabet; when real numbers are needed to represent concepts, it is a function $\mathcal{R} : (\Sigma \cup \mathbb{R})^* \to C_n$. A string $\sigma$ with $\mathcal{R}(\sigma) = c$ is a *representation* of $c$, and a concept may have many representations. The scheme comes with a size measure, which may be any mapping $\mathrm{size}$ that assigns a natural number $\mathrm{size}(\sigma)$ to each string $\sigma$. The size of a concept $c \in C_n$ that has at least one representation is the size of its smallest representation:

$$
\mathrm{size}(c) = \min \{\mathrm{size}(\sigma) : \mathcal{R}(\sigma) = c\}.
$$

The most realistic size measure is the length of a binary encoding ($\Sigma = \{0, 1\}$), with one unit charged for each real number in representations that use them, and the size measures used for the classes studied are always within a polynomial factor of that binary length. A *representation class* $C = \bigcup_{n \ge 1} C_n$ is a family of concept classes $C_n$ over $X_n$, each with a fixed representation scheme. For example, let $C_n$ be the class of conjunctions of literals over the Boolean variables $x_1, \dots, x_n$, with the size of a conjunction its number of literals, so that $\mathrm{size}(c) \le 2n$; then $C = \bigcup_{n \ge 1} C_n$ is a representation class over $\bigcup_{n \ge 1} \{0, 1\}^n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. Kearns and U. V. Vazirani, *An Introduction to Computational Learning Theory*, MIT Press, 1994, Section 1.2.1, pp. 7–8 (instance spaces, concepts and concept classes), Section 1.2.2, pp. 12–15 (representation schemes; the size measure, which may be any mapping to the natural numbers, p. 13, and is always within a polynomial factor of the binary length, pp. 13–14; the size of a concept; representation classes over $X_n$), and Section 1.3, p. 16 (the size of a conjunction).
