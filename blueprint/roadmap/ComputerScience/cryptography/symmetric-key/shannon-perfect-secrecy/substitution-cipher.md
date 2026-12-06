# The substitution cipher

Let $\Sigma$ be a finite alphabet and $n$ a natural number. The
substitution cipher on words of length $n$ over $\Sigma$ is the private-key encryption scheme
whose messages and ciphertexts are the words $w = (w_0, \dots, w_{n-1})$ of $n$ letters of
$\Sigma$ and whose keys are the permutations of $\Sigma$, the key $k$ being drawn uniformly. It
encrypts a message $m$ letterwise as $(k(m_0), \dots, k(m_{n-1}))$, and it decrypts a ciphertext
$c$ letterwise as $(k^{-1}(c_0), \dots, k^{-1}(c_{n-1}))$.

## Sources

- Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, Section 2.1, Example 2.3; the key is drawn uniformly as in Definition 2.1.
