# Puncturable pseudorandom functions

**Setting.** For each security parameter $n \in \mathbb N$ let $K_n$, $X_n$ and $Y_n$ be finite sets of keys, inputs and outputs, with $K_n$ and $Y_n$ nonempty, and let $F_n \colon K_n \times X_n \to Y_n$ be a keyed function. Let $\mathrm{PK}_n$ be a set of *punctured keys*, with a *puncturing map* $\mathsf{Puncture}_n \colon K_n \times X_n \to \mathrm{PK}_n$ and an *evaluation map* $\mathsf{Eval}_n \colon \mathrm{PK}_n \times X_n \to Y_n \cup \{\bot\}$, where $\bot$ stands for "no value". Let $S_n$ and $R_n$ be finite nonempty sets of coins for distinguishers and for adversaries. Two predicates, supplied by the caller, say which families are *admissible*: $\mathrm{Adm}_{\mathrm{PRF}}$ on families of distinguishers (oracle algorithms that query a function from $X_n$ to $Y_n$ and use coins in $S_n$) and $\mathrm{Adm}_{\mathrm{sel}}$ on families of selective adversaries, defined below. The intended classes consist of the efficient families; the definition imposes no running-time or encoding condition itself.

**Definition.** The tuple $(F, \mathsf{Puncture}, \mathsf{Eval})$ is a *puncturable PRF* (for the admissible classes $\mathrm{Adm}_{\mathrm{PRF}}$ and $\mathrm{Adm}_{\mathrm{sel}}$) if

1. every input set $X_n$ is nonempty;
2. $F$ is PRF-secure relative to $\mathrm{Adm}_{\mathrm{PRF}}$ in the sense of [asymptotic PRF security relative to a class of distinguishers](../../../symmetric-key/pseudorandom-functions/prfsecure.md);
3. (functionality preservation) for all $n$, every key $k \in K_n$ and all inputs $x^{*}, x \in X_n$ with $x \ne x^{*}$,

    $$\mathsf{Eval}_n\bigl(\mathsf{Puncture}_n(k, x^{*}), x\bigr) = F_n(k, x);$$

    the value of $\mathsf{Eval}_n$ at the punctured point $x^{*}$ itself is unrestricted;
4. (selective pseudorandomness at the punctured point) every selective adversary family in $\mathrm{Adm}_{\mathrm{sel}}$ has negligible advantage. A *selective adversary* for $n$ maps its coins $r \in R_n$ to a point $x^{*} \in X_n$ and a Boolean test $T$ of a punctured key and an output, so that $x^{*}$ is chosen from the coins alone, before any key is drawn. Its advantage is

    $$\Bigl|\Pr\bigl[T(\mathsf{Puncture}_n(k, x^{*}),\, F_n(k, x^{*})) = 1\bigr] - \Pr\bigl[T(\mathsf{Puncture}_n(k, x^{*}),\, u) = 1\bigr]\Bigr|,$$

    where $r \in R_n$, $k \in K_n$ and $u \in Y_n$ are drawn independently and uniformly and $(x^{*}, T)$ is the adversary's output on $r$. This is the statement that $(K\{x^{*}\}, F(K, x^{*}))$ and $(K\{x^{*}\}, U)$ are computationally indistinguishable, with $K\{x^{*}\} = \mathsf{Puncture}(K, x^{*})$ and $U$ uniform on the outputs.

## Sources

- Amit Sahai, Brent Waters, "How to Use Indistinguishability Obfuscation: Deniable Encryption, and More", STOC (2014), IACR ePrint 2013/454.
- Dan Boneh, Brent Waters, "Constrained Pseudorandom Functions and Their Applications", ASIACRYPT (2013).
- Elette Boyle, Shafi Goldwasser, Ioana Ivan, "Functional Signatures and Pseudorandom Functions", PKC (2014).
- Aggelos Kiayias, Stavros Papadopoulos, Nikos Triandopoulos, Thomas Zacharias, "Delegatable Pseudorandom Functions and Applications", CCS (2013).
