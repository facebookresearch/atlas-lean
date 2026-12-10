# Trading networks with imperfectly transferable utility

There is a finite set $F$ of firms and a finite set $\Omega$ of trades; each trade $\omega$ has a buyer $b(\omega) \in F$ and a seller $s(\omega) \in F$, with $s(\omega) \ne b(\omega)$. A *contract* is a pair $(\omega, p_\omega)$ of a trade and a price $p_\omega \in \mathbb R$, so the set of contracts is $X = \Omega \times \mathbb R$. For $Y \subseteq X$, $\tau(Y)$ is the set of trades of its contracts, and $Y$ is an *outcome* if no trade appears in two of its contracts. For a firm $f$, $\Xi_{\to f}$, $\Xi_{f \to}$ and $\Xi_f = \Xi_{\to f} \cup \Xi_{f \to}$ are the trades of $\Xi \subseteq \Omega$ in which $f$ buys, sells, or takes part, and $Y_{\to f}$, $Y_{f \to}$ and $Y_f$ are defined in the same way for contracts. An *arrangement* $[\Xi; p]$ is a set $\Xi \subseteq \Omega$ of trades with a price vector $p \in \mathbb R^\Omega$; its outcome is $\kappa([\Xi; p]) = \{(\omega, p_\omega) : \omega \in \Xi\}$.

Firm $f$ has a utility function $u_f(\Xi, t)$, with values in $\mathbb R \cup \{-\infty\}$, of a set $\Xi \subseteq \Omega_f$ of its trades and a vector $t \in \mathbb R^{\Omega_f}$ of the transfers it receives on its trades. Each $u_f(\Xi, t)$ is continuous in $t$; for $t \le t'$ with $t \ne t'$, $u_f(\Xi, t) \le u_f(\Xi, t')$, with equality only when $u_f(\Xi, t) = -\infty$; and $u_f(\emptyset, 0)$ is finite. The value $-\infty$ marks technologically infeasible sets of trades. With $u_f(\Xi, t) = v_f(\Xi) + \sum_{\omega \in \Omega_f} t_\omega$ this is the model with transferable utility.

A firm receives $p_\omega$ on a realized sale, pays $p_\omega$ on a realized purchase, and receives nothing on a trade not realized. Its *demand* at prices $p \in \mathbb R^{\Omega_f}$ is

$$D_f(p) = \operatorname*{arg\,max}_{\Xi \subseteq \Omega_f} u_f\big(\Xi, (p_{\Xi_{f \to}}, (-p)_{\Xi_{\to f}}, 0_{\Omega_f \setminus \Xi})\big),$$

and for an outcome $Y \subseteq X_f$ its utility $U_f(Y)$ is $u_f$ of the trades of $Y$ and the transfers these contracts give $f$. The *choice correspondence* sends $Y \subseteq X_f$ to the set $C_f(Y)$ of outcomes $Z \subseteq Y$ maximizing $U_f(Z)$.

- An arrangement $[\Xi; p]$ is a *competitive equilibrium* if $\Xi_f \in D_f(p_{\Omega_f})$ for every firm $f$, and $A$ is a *competitive equilibrium outcome* if $A = \kappa([\Xi; p])$ for some competitive equilibrium.
- An outcome $A$ is *individually rational* if $A_f \in C_f(A_f)$ for every $f$.
- A *trail* is a sequence of contracts $(x_1, \dots, x_n)$ with $b(x_i) = s(x_{i+1})$ for $1 \le i \le n - 1$, writing $b$ and $s$ for the buyer and seller of a contract's trade. A trail $(z_1, \dots, z_n) \in (X \setminus A)^n$ *locally blocks* an outcome $A$ if $z_1 \in Y \setminus A$ for all $Y \in C_{f_1}(A_{f_1} \cup \{z_1\})$, where $f_1 = s(z_1)$; for $1 \le i \le n - 1$, $\{z_i, z_{i+1}\} \subseteq Y \setminus A$ for all $Y \in C_{f_{i+1}}(A_{f_{i+1}} \cup \{z_i, z_{i+1}\})$, where $f_{i+1} = b(z_i) = s(z_{i+1})$; and $z_n \in Y \setminus A$ for all $Y \in C_{f_{n+1}}(A_{f_{n+1}} \cup \{z_n\})$, where $f_{n+1} = b(z_n)$.
- An outcome is *trail-stable* if it is individually rational and no trail locally blocks it.

## Remarks

The source does not state that a trade's buyer and seller differ, but presupposes it: the transfer vector in the demand above has one entry per trade, $p_\omega$ on a sale and $-p_\omega$ on a purchase, and the supplement's Definition E.2 names the firm shared by adjacent contracts of a circuit as $f_i = s(z_i) = b(z_{i-1})$, with $z_0 = z_n$, which for $n = 1$ would make a single trade with $s(z_1) = b(z_1)$ a circuit.

## Depends on

None: the model uses only finite sets, real prices and extended-real utilities.

## Proof depends on

None: a definition has no proof.

## Related topics

- [Trading networks with transferable utility](trading-networks-with-transferable-utility.md): the quasilinear special case.

## Sources

- Tamás Fleiner, Ravi Jagadeesan, Zsuzsanna Jankó and Alexander Teytelboym, "Trading networks with frictions", Econometrica 87 (2019), 1633–1661, Section 2 (the model, demand and choice correspondences, Definition 1) and Section 5 (Definitions 2, 4 and 5); read in the published article. <https://doi.org/10.3982/ECTA14159>
- Tamás Fleiner, Ravi Jagadeesan, Zsuzsanna Jankó and Alexander Teytelboym, Supplement to "Trading networks with frictions", Econometrica Supplementary Material (2019), Appendix E.1, Definition E.2 (locally blocking circuits); read in the publisher's copy. <https://www.econometricsociety.org/publications/econometrica/forthcoming-papers/2019/09/01/trading-networks-frictions/supp/ecta200046-sup-0001-Supplement.pdf>
