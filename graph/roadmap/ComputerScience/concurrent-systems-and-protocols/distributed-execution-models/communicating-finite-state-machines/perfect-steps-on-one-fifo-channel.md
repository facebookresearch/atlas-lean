# Perfect steps on one FIFO channel

A channel machine has finite control and a queue of unbounded capacity. In a *perfect* run, the only way a message leaves the queue is by a read at its head.

Take a finite set $Q$ of control states, a finite message alphabet $A$ and one channel: the control states $S$, messages $M$ and a channel of [Lossy channel systems](lossy-channel-systems.md), without its loss steps. Use Schnoebelen's rules, which transfer whole words and have no separate action labels. A machine is specified by a finite set of rules $(q,\mathit{op},u,r)$ with $q,r\in Q$, $\mathit{op}\in\{!,?\}$ and $u\in A^*$. In a configuration $(q,w)$ the word $w\in A^*$ lists the oldest message first.

For each rule and each $v\in A^*$ the corresponding perfect step is

- $(q,v)\to(r,vu)$ for a write $!$;
- $(q,uv)\to(r,v)$ for a read $?$.

These are all the steps. In particular, reading the empty word is allowed by a rule with $u=\varepsilon$ whether or not the queue is empty. Write $\to^*$ for reachability by finitely many perfect steps, including zero.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, [*Verifying Lossy Channel Systems has Nonprimitive Recursive Complexity*](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/Sch-IPL2002.pdf), author's copy, §2, pp. 2–3 (one automaton, word rules and perfect steps), and §2.1, p. 3 (finite perfect runs), with the channel set a singleton here. Journal edition: *Information Processing Letters* 83(5), 2002, [pp. 251–261](https://doi.org/10.1016/S0020-0190(01)00337-4) (not read; unverified).
