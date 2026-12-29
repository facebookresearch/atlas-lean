# Encoding queue-machine configurations as deconfined global types with queues

Let $M=(Q,\Sigma,\Gamma,\triangleleft,s,\delta)$ be a queue machine. Fix distinct participants $\mathsf{p}$ and $\mathsf{r}$ and use the symbols of $\Gamma$ as distinct labels. Write $!b;H$ for a singleton output of label $b$ from $\mathsf{p}$ to $\mathsf{r}$ followed by $H$, and $?\{a;H_a\}_{a\in\Gamma}$ for an input at $\mathsf{r}$ from $\mathsf{p}$ with one branch per label $a\in\Gamma$ and continuation $H_a$. For each $q\in Q$ and $a\in\Gamma$, write $\delta(q,a)=(t_{q,a},b_{q,a,1}\cdots b_{q,a,n_{q,a}})$, with $n_{q,a}\ge 0$ and $b_{q,a,j}\in\Gamma$ for $1\le j\le n_{q,a}$. Define the regular deconfined global types $\mathsf{G}_q$ by unfolding the finite system with one equation for each $q\in Q$:

$$
\mathsf{G}_q=?\{a;\ !b_{q,a,1};\ \dots;\ !b_{q,a,n_{q,a}};\ \mathsf{G}_{t_{q,a}}\}_{a\in\Gamma}.
$$

The continuation of branch $a$ has exactly $n_{q,a}$ output prefixes, so it is just $\mathsf{G}_{t_{q,a}}$ when $n_{q,a}=0$. For $w\in\Gamma^*$, let $\widehat w$ be the message queue obtained by replacing each letter $a$ by $\langle\mathsf{p},a,\mathsf{r}\rangle$ in order. The encoding of $(q,w)$ is the type configuration $\mathsf{G}_q\parallel\widehat w$, pairing the type with that message queue.

## Depends on

- [Queue machines](queue-machine.md)
- [Global Type](balanced-type-configurations-of-deconfined-globa/global-type.md)
- [Regular](balanced-type-configurations-of-deconfined-globa/regular.md)
- [Message](balanced-type-configurations-of-deconfined-globa/message.md)

## Proof depends on

None.

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3 (2023), doi:10.46298/lmcs-19(1:3)2023, arXiv:2111.11984v6, Section 5, encoding immediately before Theorem 5.3, p. 3:29.
