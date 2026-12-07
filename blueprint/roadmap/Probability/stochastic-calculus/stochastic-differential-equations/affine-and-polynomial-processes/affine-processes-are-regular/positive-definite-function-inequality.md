# An inequality for positive definite functions

Let $\Theta : \mathbb{R}^d \to \mathbb{C}$ be positive definite, that is, for all $N \in \mathbb{N}$ and $y_1, \dots, y_N \in \mathbb{R}^d$ the matrix
$(\Theta(y_j - y_k))_{j,k=1}^N$ is Hermitian positive semidefinite, and let $\Theta(0) = 1$. Then for all $y, z \in \mathbb{R}^d$,

$$
|\Theta(y+z) - \Theta(y)\Theta(z)|^2 \le \bigl(1 - |\Theta(y)|^2\bigr)\bigl(1 - |\Theta(z)|^2\bigr) \le 1 .
$$

## Depends on

None. Every notion the statement uses is defined on this page.

## Proof depends on

None among the pages here. The source derives the inequality from the nonnegativity of the determinant of a $3 \times 3$ positive
semidefinite matrix whose entries are $\Theta(0)$, $\Theta(y)$, $\Theta(z)$, $\Theta(y+z)$ and their conjugates, and refers to Jacob, *Pseudo Differential Operators and Markov
Processes*, Vol. I, 2001, Lemma 3.5.10, for the details, which are not linked from this page.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 3, Lemma 3.2 and its proof. Read in the publisher's free-to-read published version.
