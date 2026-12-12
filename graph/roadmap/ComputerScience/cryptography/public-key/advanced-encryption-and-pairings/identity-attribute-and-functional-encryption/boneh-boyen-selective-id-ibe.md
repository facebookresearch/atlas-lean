# Boneh–Boyen selective-identity IBE without random oracles

Boneh and Boyen built identity-based encryption secure against selective-identity attacks in the standard model, one scheme from decisional bilinear Diffie–Hellman and one from the decisional bilinear Diffie–Hellman inversion assumption.

**Theorem (Boneh–Boyen, 2004).** Let $G, G_T$ be groups of prime order $p$ with generator $g$ and non-degenerate bilinear map $e : G \times G \to G_T$, and let identities lie in $\mathbb{Z}_p$. (a) BB1: the public parameters are $g, g_1 = g^\alpha, g_2, h$ with $\alpha \in \mathbb{Z}_p$ uniform, $g_2, h \in G$ uniform, and the master key is $g_2^\alpha$; the key for $\mathrm{ID}$ is $(g_2^\alpha (g_1^{\mathrm{ID}} h)^r, g^r)$ for uniform $r$; a message $M \in G_T$ is encrypted as $(e(g_1, g_2)^s M, g^s, (g_1^{\mathrm{ID}} h)^s)$ for uniform $s$. If the decisional BDH problem (distinguish $e(g,g)^{abc}$ from uniform given $g^a, g^b, g^c$) is $(t, \varepsilon)$-hard, then BB1 is $(t', q_{\mathrm{ID}}, \varepsilon)$ IND-sID-CPA secure for every $q_{\mathrm{ID}}$ and $t' < t - \Theta(\tau q_{\mathrm{ID}})$, where $\tau$ is the time of an exponentiation; the same construction extends to a hierarchical scheme of every fixed depth $\ell$ with the same assumption. (b) BB2: for an integer $q \ge 1$, the decisional $q$-BDHI problem asks to distinguish $e(g,g)^{1/x}$ from a uniform element of $G_T$ given $(g, g^x, g^{x^2}, \dots, g^{x^q})$; if it is $(t, \varepsilon)$-hard, the second scheme is $(t', q_{\mathrm{ID}}, \varepsilon)$ IND-sID-CPA secure for $q_{\mathrm{ID}} < q$ and $t' < t - \Theta(\tau q^2)$. (c) Applying the Canetti–Halevi–Katz transformation with a strongly unforgeable one-time signature scheme to a selective-identity CPA-secure IBE yields an IND-CCA2 secure public-key encryption scheme; applying it to the depth-$(\ell + 1)$ hierarchical scheme from (a) yields a selective-identity CCA-secure hierarchical IBE of depth $\ell$.

## Expansion

For BB1 the simulator receives the target identity $\mathrm{ID}^*$ before publishing parameters and sets $g_1 = g^a$, $g_2 = g^b$, $h = g_1^{-\mathrm{ID}^*} g^{\delta}$ for random $\delta$. For $\mathrm{ID} \ne \mathrm{ID}^*$ the factor $g_1^{\mathrm{ID} - \mathrm{ID}^*}$ is invertible in the exponent, so a key $(g_2^{-\delta/(\mathrm{ID} - \mathrm{ID}^*)} (g_1^{\mathrm{ID}} h)^{r'}, g_2^{-1/(\mathrm{ID} - \mathrm{ID}^*)} g^{r'})$ is computable without $g_2^a$, and the challenge ciphertext embeds $g^c$ and the decisional value $T$, so the advantage transfers exactly. For BB2 the simulator uses the powers of $x$ to build parameters for which keys of all but the target identity are computable through polynomial division. In (c), the one-time signature verification key serves as the identity, so the CCA decryption oracle can be answered by key extraction for identities other than the challenge one.

Key unstated prerequisites needed before this node is ready for formalization:

- Selective-identity IND-CPA security for (hierarchical) identity-based encryption.
- The decisional BDH and decisional $q$-BDHI assumptions with their exact input tuples.
- The Canetti–Halevi–Katz transformation and strongly unforgeable one-time signatures.

## Depends on

- [Identity-based encryption and its security notions](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)
- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- D. Boneh and X. Boyen, "Efficient Selective-ID Secure Identity-Based Encryption Without Random Oracles", Advances in Cryptology – EUROCRYPT 2004, LNCS 3027, 223–238, [https://doi.org/10.1007/978-3-540-24676-3_14](https://doi.org/10.1007/978-3-540-24676-3_14) (the security theorem for BB1 under decisional BDH, its hierarchical extension, the security theorem for the second scheme under decisional BDHI, and the section on chosen-ciphertext security).
