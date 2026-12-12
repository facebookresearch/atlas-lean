# Equivalence of Rabin oblivious transfer and 1-out-of-2 oblivious transfer

Crépeau showed that Rabin's oblivious transfer, in which a bit is received with probability one half, and one-out-of-two oblivious transfer can each be built from the other with information-theoretic security.

**Theorem (Crépeau, 1988).** Work in the hybrid model with an ideal Rabin oblivious transfer: it takes a bit $b$ from the sender and gives the receiver $b$ with probability $1/2$ and an erasure symbol otherwise, independently across invocations, the sender learning nothing about which case occurred. One-out-of-two oblivious transfer takes bits $b_0, b_1$ from the sender and a choice $c \in \{0,1\}$ from the receiver, gives $b_c$ to the receiver, and reveals nothing about $c$ to the sender. Let $k \ge 3$ and $m = \lfloor k/3 \rfloor$.

(a) There is a two-message protocol on top of $k$ independent Rabin transfers, in which the sender checks that the receiver's two index sets $I_0, I_1 \subseteq [k]$ are disjoint and each of size exactly $m$, and aborts otherwise. Its guarantees are stated as properties of views, not as simulation-based security. First, against every, possibly malicious, sender, the sender's view is independent of $c$. Second, an honest receiver interacting with an honest sender obtains $b_c$, except with probability $e^{-\Omega(k)}$. Third, against every, possibly malicious, receiver whose sets pass the check, except with probability $e^{-\Omega(k)}$ over the Rabin erasures, there is $j \in \{0,1\}$ such that the receiver's view is independent of $b_j$ when the sender's bits $r_\ell$ are uniform. Crépeau's paper presents the reduction with a uniformly random transferred choice. The chosen-choice form with explicit set checks stated here is a direct variant, and it is not claimed to realize the ideal functionality against malicious parties.

(b) In the semi-honest model, Rabin oblivious transfer can be implemented from one instance of one-out-of-two oblivious transfer and one bit of further communication, with perfect security. The sender picks a uniform $s$ and inputs $b_s = b$ and $b_{1-s} = 0$. The receiver uses a uniform choice $c$. After the transfer the sender announces $s$, and the receiver outputs the received bit if $c = s$; otherwise it discards the dummy output and outputs an erasure. No stronger corruption model is claimed for (b).

## Expansion

In (a) the sender transmits $k$ uniform bits $r_1, \dots, r_k$ by Rabin transfers. If fewer than $m$ positions were received or fewer than $m$ were erased, the honest receiver aborts, which happens with probability $e^{-\Omega(k)}$ by a Chernoff bound. Otherwise it picks disjoint sets $I_c$ of received positions and $I_{1-c}$ of erased positions, each of size $m$, and sends $(I_0, I_1)$. The sender verifies disjointness and sizes and replies with $b_j \oplus \bigoplus_{\ell \in I_j} r_\ell$ for $j = 0, 1$. The sets reveal nothing about $c$, because the erasure pattern is independent of the sender's view. Without the check, a malicious receiver could send $I_0 = I_1$, making the two pads identical and revealing $b_0 \oplus b_1$. With valid sets, the receiver sees both pads only if it received all $2m$ positions of $I_0 \cup I_1$. By a Chernoff bound, the number of received positions is at least $2m$ only with probability $e^{-\Omega(k)}$. Otherwise one of the sets contains an erased position, whose uniform bit $r_\ell$ masks the corresponding $b_j$ perfectly. In (b), a receiver with uniform choice $c$ learns $b$ exactly when $c = s$, with probability $1/2$, and the sender learns nothing about $c$ from the ideal transfer.

Key unstated prerequisites needed before this node is ready for formalization:

- Ideal Rabin and one-out-of-two oblivious transfer functionalities, the Rabin hybrid model, and view-based security properties.
- Chernoff bounds for the number of received positions.
- Masking with parities of disjoint index sets and the set-validity check.

## Depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Proof depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Sources

- C. Crépeau, "Equivalence between two flavours of oblivious transfers", Advances in Cryptology – CRYPTO 1987, LNCS 293, Springer (1988), 350–354, [https://doi.org/10.1007/3-540-48184-2_30](https://doi.org/10.1007/3-540-48184-2_30) (§§2–4: the reduction of one-out-of-two oblivious transfer to Rabin oblivious transfer with a uniformly random transferred choice, its analysis, and the converse reduction).
