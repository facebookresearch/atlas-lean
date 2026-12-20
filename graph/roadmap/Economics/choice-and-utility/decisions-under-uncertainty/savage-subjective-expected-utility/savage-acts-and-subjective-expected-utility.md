# Savage acts and the subjective expected utility model

Savage's framework models a decision maker who ranks acts, functions from an abstract set of states of the world to a set of consequences, with no probabilities given in advance.

**Setting.** Let $S$ be a nonempty set of *states*; every subset $A \subseteq S$ is an *event*. Let $X$ be a nonempty set of *consequences*. An *act* is any function $f\colon S \to X$, and $\mathcal{F} = X^S$ is the set of all acts. Each consequence $x \in X$ is identified with the constant act $s \mapsto x$. For acts $f, g$ and an event $A$, write $f_A g$ for the act equal to $f$ on $A$ and to $g$ on $S \setminus A$; for consequences $x, y$ the act $x_A y$ is defined in the same way. A *preference* is a binary relation $\succsim$ on $\mathcal{F}$, with asymmetric part $\succ$ and symmetric part $\sim$.

**Definition (conditional preference and null events).** For an event $A$ and acts $f, g$, write $f \succsim_A g$ if $f_A h \succsim g_A h$ for every act $h$, and $f \sim_A g$ if both $f \succsim_A g$ and $g \succsim_A f$. An event $A$ is *null* if $f \sim_A g$ for all acts $f, g$.

**Definition (finitely additive probability).** A *finitely additive probability* on $S$ is a function $\mu\colon 2^S \to [0,1]$ with $\mu(S) = 1$ and $\mu(A \cup B) = \mu(A) + \mu(B)$ whenever $A \cap B = \emptyset$. It is *convex-ranged* if for every event $A$ and every $\alpha \in [0,1]$ there is an event $B \subseteq A$ with $\mu(B) = \alpha\,\mu(A)$.

**Definition (integral of a bounded function).** For a simple function $\varphi = \sum_{i=1}^{n} c_i \mathbf{1}_{A_i}$, where $A_1, \dots, A_n$ partition $S$, set $\int \varphi\,d\mu = \sum_{i=1}^{n} c_i\,\mu(A_i)$. Since $\lvert \int \varphi\,d\mu - \int \psi\,d\mu \rvert \le \sup_{s \in S} \lvert \varphi(s) - \psi(s) \rvert$ for simple $\varphi, \psi$, the integral extends uniquely to every bounded $\varphi\colon S \to \mathbb{R}$ as the limit of $\int \varphi_k\,d\mu$ along any sequence of simple functions $\varphi_k$ converging uniformly to $\varphi$.

**Definition (subjective expected utility representation).** A pair $(u, \mu)$, where $u\colon X \to \mathbb{R}$ is bounded and $\mu$ is a finitely additive probability on $S$, is a *subjective expected utility representation* of $\succsim$ if for all acts $f, g$:

$$f \succsim g \iff \int u \circ f\,d\mu \ge \int u \circ g\,d\mu.$$

Equivalently, the function $f \mapsto \int u \circ f\,d\mu$ represents $\succsim$ on $\mathcal{F}$.

## Depends on

- [Rational preference relation](../../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](../../ordinal-utility-representation/represents.md)

## Sources

- Leonard J. Savage, *The Foundations of Statistics*, Wiley, 1954; 2nd rev. ed., Dover, 1972, Chapter 5, Sections 5.3–5.4.
- Peter C. Fishburn, *Utility Theory for Decision Making*, Wiley, 1970, [DTIC AD0708563](https://apps.dtic.mil/sti/pdfs/AD0708563.pdf), Chapter 14: Section 14.1, Theorem 14.1, pp. 192–193 (Savage's theory on all functions from states to consequences, with a probability measure on all subsets of $S$ and a bounded utility unique up to a positive linear transformation) and Section 14.5, Theorem 14.5, p. 206 (boundedness of utility).
