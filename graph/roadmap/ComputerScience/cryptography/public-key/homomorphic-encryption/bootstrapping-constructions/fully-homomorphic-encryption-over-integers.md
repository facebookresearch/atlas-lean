# Fully homomorphic encryption over the integers

Van Dijk, Gentry, Halevi and Vaikuntanathan built a somewhat homomorphic encryption scheme using only integer addition and multiplication, secure under the approximate greatest common divisor assumption, and made it fully homomorphic by Gentry's squashing and bootstrapping.

**Theorem (van Dijk–Gentry–Halevi–Vaikuntanathan, 2010).** Let $\lambda$ be the security parameter and set $\rho = \lambda$, $\rho' = 2\lambda$, $\eta = \tilde O(\lambda^2)$, $\gamma = \tilde O(\lambda^5)$ and $\tau = \gamma + \lambda$. For an odd $\eta$-bit integer $p$ let $\mathcal{D}_{\gamma,\rho}(p)$ output $x = p a + r$ with $a$ uniform in $\mathbb{Z} \cap [0, 2^\gamma/p)$ and $r$ uniform in $\mathbb{Z} \cap (-2^\rho, 2^\rho)$. For an integer $z$ and modulus $d$ let $[z]_d$ be the representative of $z$ modulo $d$ in $(-d/2, d/2]$. Key generation picks the secret key $p$, samples $x_0, \dots, x_\tau$ from $\mathcal{D}_{\gamma,\rho}(p)$, relabels so that $x_0$ is the largest, and restarts unless $x_0$ is odd and $[x_0]_p$ is even. To encrypt $m \in \{0,1\}$, pick a uniform subset $S \subseteq \{1, \dots, \tau\}$ and a uniform integer $r \in (-2^{\rho'}, 2^{\rho'})$ and output $c = [m + 2r + 2\sum_{i \in S} x_i]_{x_0}$; decryption outputs $[c]_p \bmod 2$. Evaluation applies the integer additions and multiplications of an arithmetic circuit to ciphertexts. (a) Correctness: call a multivariate integer polynomial $f$ permitted if $\lvert f(z_1, \dots, z_t) \rvert \le 2^{\eta - 4}$ whenever $\lvert z_j \rvert \le 2^{\rho' + 2}$ for all $j$; this holds, for instance, if $f$ has degree $d$ and $\ell_1$ coefficient norm $\lvert f \rvert_1$ with $d \le (\eta - 4 - \log_2 \lvert f \rvert_1)/(\rho' + 2)$. Evaluating any permitted polynomial on fresh encryptions of $m_1, \dots, m_t$ gives a ciphertext that decrypts to $f(m_1, \dots, m_t) \bmod 2$. (b) Security: the scheme is semantically secure if the approximate-GCD problem with parameters $(\rho, \eta, \gamma)$ is hard, namely recovering $p$ from polynomially many samples of $\mathcal{D}_{\gamma,\rho}(p)$. (c) Full homomorphism: after squashing the decryption circuit with a sparse-subset-sum hint, the scheme is bootstrappable, so it yields a leveled fully homomorphic scheme under approximate GCD and sparse subset sum, and an unbounded fully homomorphic scheme under the additional assumption that it is circular secure.

## Expansion

Decryption is correct as long as the noise $[c]_p$, which is the integer obtained by evaluating $f$ on the noises of the inputs, stays below $p/2$ in absolute value; the reduction modulo $x_0$ adds a multiple of $x_0$, whose own noise is even by the key-generation condition, so parity is preserved with centered representatives. The degree bound is not by itself enough: the coefficient norm also enters, because an expression such as $N z$ has degree one but noise growing with $N$. Security reduces approximate GCD to distinguishing encryptions of $0$ and $1$ through a learning argument: an encryption distinguisher yields a predictor for the parity of the quotient $\lfloor z/p \rceil$, which in turn recovers $p$ by a binary-GCD style procedure. Squashing adds to the public key a set of rational numbers with a hidden sparse subset summing to $1/p$, which lowers the degree of decryption below the permitted bound.

Key unstated prerequisites needed before this node is ready for formalization:

- The approximate-GCD distribution $\mathcal{D}_{\gamma,\rho}(p)$ and the centered reduction $[\cdot]_d$.
- Permitted polynomials defined by a bound on the evaluated noise, and the degree-and-coefficient criterion.
- Gentry's squashing and bootstrapping theorem, the sparse subset sum assumption and circular security.

## Depends on

- [Fully Homomorphic](../fully-homomorphic.md)

## Proof depends on

- [Gentry's bootstrapping theorem](../gentry-s-bootstrapping-theorem.md)
- [Fully Homomorphic](../fully-homomorphic.md)

## Sources

- M. van Dijk, C. Gentry, S. Halevi and V. Vaikuntanathan, "Fully Homomorphic Encryption over the Integers", Advances in Cryptology – EUROCRYPT 2010, LNCS 6110, 24–43, [https://doi.org/10.1007/978-3-642-13190-5_2](https://doi.org/10.1007/978-3-642-13190-5_2) (the somewhat homomorphic scheme with its correctness lemma for permitted polynomials, the semantic-security theorem from approximate GCD, and the squashing and bootstrapping section).
