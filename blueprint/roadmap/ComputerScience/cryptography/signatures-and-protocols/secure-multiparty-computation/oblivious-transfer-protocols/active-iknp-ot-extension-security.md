# Active security of KOS oblivious-transfer extension

Augmenting IKNP with the KOS linear-combination check and $\kappa + s$ sacrificial padding rows UC-realizes $m$ batched oblivious transfers against active adversaries in the $\mathcal{F}_{\mathrm{OT}}$-hybrid random oracle model.

Let $\kappa \ge 1$ be the computational security parameter, $s \ge 1$ the statistical security parameter, $m = \mathrm{poly}(\kappa)$, and $H$ a random oracle (or leakage-tolerant correlation-robust hash family). Consider the KOS active OT extension protocol executing $\kappa$ base OTs via $\mathcal{F}_{\mathrm{OT}}$, IKNP matrix transfer over $m' = m + \kappa + s$ rows (the last $\kappa + s$ rows serving as uniform random padding), the KOS $\mathbb{F}_{2^\kappa}$ consistency check using a coin-tossed challenge $\chi$, and final random-oracle masking of the $m$ output message pairs.

**Theorem (Keller–Orsini–Scholl).** The KOS OT extension protocol UC-realizes the ideal $m$-fold batched 1-out-of-2 oblivious transfer functionality $\mathcal{F}_{\mathrm{OT}}^m$ against static active (malicious) corruptions of either the sender or the receiver in the $(\mathcal{F}_{\mathrm{OT}}, \mathcal{F}_{\mathrm{coin}})$-hybrid and random oracle model, with communication overhead $O(\kappa(\kappa + s))$ bits beyond semi-honest IKNP (independent of $m$).

## Proof sketch

Against a malicious sender, because the linear check value $x = \sum_{j=1}^{m'} r_j \chi_j$ reveals $\kappa$ bits of linear information about $r$, the $\kappa + s$ independent random padding rows mask the receiver's $m$ real choice bits within statistical distance $2^{-s}$ (via the leftover hash lemma / rank of the $\kappa \times (\kappa + s)$ random $\mathbb{F}_2$-linear projection), preserving receiver privacy. Against a malicious receiver, the simulator extracts $(t^i, u^i)$ from $\mathcal{F}_{\mathrm{OT}}$, derives $r$, applies the KOS consistency check lemma to bound the probability of guessing $|S|$ bits of $\Delta$ by $2^{-|S|} + 2^{-\kappa}$, and relies on the random oracle (or leakage-tolerant correlation-robust hash) to keep all unchosen sender messages pseudorandom despite the bounded residual leakage on $\Delta$.

## Depends on

- [KOS linear-combination consistency check for active OT extension](kos-active-ot-extension-consistency-check.md)
- [IKNP oblivious-transfer extension](iknp-ot-extension.md)
- [Correlation-robust hash functions](correlation-robust-hash.md)
- [UC emulation](../uc-emulation.md)

## Proof depends on

- [KOS linear-combination consistency check for active OT extension](kos-active-ot-extension-consistency-check.md)
- [IKNP oblivious-transfer extension](iknp-ot-extension.md)
- [Correlation-robust hash functions](correlation-robust-hash.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)
- [UC emulation](../uc-emulation.md)

## Sources

- M. Keller, E. Orsini, and P. Scholl, "Actively Secure OT Extension with Optimal Overhead", *CRYPTO 2015*, LNCS 9215, Theorem 1 ([DOI 10.1007/978-3-662-47989-6_35](https://doi.org/10.1007/978-3-662-47989-6_35)).
