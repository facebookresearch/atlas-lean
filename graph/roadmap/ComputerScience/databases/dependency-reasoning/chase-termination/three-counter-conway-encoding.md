# Residue-class multipliers encode three-counter machine steps

Fix a deterministic three-counter machine with an unread step counter. Enumerate its states as $s_1,\ldots,s_m$, with $s_1$ initial. Let $p_1,\ldots,p_{m+3}$ be the first $m+3$ primes in increasing order and put $P=\prod_{j=1}^{m+3}p_j$. Encode the configuration $c=(s_j,c_1,c_2,c_3)$ by $e(c)=p_jp_{m+1}^{c_1}p_{m+2}^{c_2}p_{m+3}^{c_3}$. Define $c^+$ to be the configuration after one instruction from $c$ if an instruction applies, and $c$ itself otherwise. There exist positive integers $u_i,v_i$ for $0\le i<P$ such that, for every configuration $c$ with $e(c)\equiv i\pmod P$, one has $e(c^+)=u_i e(c)/v_i$.

## Depends on

- [Deterministic three-counter machines with an unread step counter](three-counter-machine-model.md)

## Proof depends on

None.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", ICALP 2014, Part II, doi:10.1007/978-3-662-43951-7_25; arXiv:1401.4840v2, Section 3.3, Theorem 5, pp. 7–8.
