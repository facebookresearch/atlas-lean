# Verification of stateful networks

Networks of hosts and finite-state middleboxes exchanging packets over channels, the AMDL language for their middleboxes, their ordered, unordered and reverting semantics, and the undecidability of safety under FIFO channels.

- [Stateful networks of middleboxes](stateful-networks-of-middleboxes.md)
- [Relation states and transitions of AMDL middleboxes](amdl-relation-effect-semantics.md)
- [Error reachability under ordered reverting semantics](ordered-reverting-error-reachability.md)
- [Error reachability is undecidable for reverting AMDL networks with FIFO channels](reverting-amdl-fifo-error-reachability-undecidable.md)

## Packet order and resets

Without resets, Alpernas et al. credit Velner et al. with undecidability for FIFO channels and EXPSPACE-completeness for unordered channels (Theorems 1 and 2(i)). Appendix B describes how one host and one middlebox with a self-loop suffice for undecidability of FIFO isolation without resets. Safety remains undecidable when middleboxes may reset but channels stay FIFO (Theorem 2(ii)). For the reverting case the authors introduce a marker: the middlebox puts it on its loop and discards packets until it sees a marker. FIFO order puts the older packets ahead of the new marker. The reset step itself does not empty the channel.

With both reordering and resets, the abstract interpretation of Alpernas et al. decides safety exactly. Its running time is polynomial in the numbers of hosts, middleboxes, channels and packets, with an exponential factor in the maximum number of distinct membership queries in one middlebox program (§§4.1–4.2). When this number can grow, checking that **no** error is reachable is coNP-hard (Theorem 2(iii), with the safety polarity of the reduction in Appendix B).

## Sources

- K. Alpernas, R. Manevich, A. Panda, M. Sagiv, S. Shenker, S. Shoham and Y. Velner, [*Abstract Interpretation of Stateful Networks*](https://arxiv.org/pdf/1708.05904v3), arXiv:1708.05904v3, §§3.2–3.3, pp. 11–12 (Theorems 1 and 2); §§4.1–4.2, pp. 13–14 (cost and Theorems 3 and 4); Appendix B, pp. 22–23 (both reductions); reference 34, p. 20. Proceedings edition: *Static Analysis*, SAS 2018, LNCS 11002, Springer, [pp. 86–106](https://doi.org/10.1007/978-3-319-99725-4_8) (not read; unverified).
- Reference 34 above: Y. Velner, K. Alpernas, A. Panda, A. Rabinovich, M. Sagiv, S. Shenker and S. Shoham, [*Some Complexity Results for Stateful Network Verification*](https://doi.org/10.1007/978-3-662-49674-9_51), TACAS 2016, pp. 811–830 (not read; unverified).
