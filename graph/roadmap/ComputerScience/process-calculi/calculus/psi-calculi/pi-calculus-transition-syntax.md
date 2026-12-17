# Transition syntax of the monadic π-calculus

Fix a countably infinite set of names. The agents are finite expressions built from the inactive agent $\mathbf{0}$, output $\overline{a}b.P$, input $a(x).P$, parallel composition $P\mid Q$, replication $!P$, restriction $(\nu a)P$, match $[a=b]P$, and binary choice $P+Q$. Here $a,b,x$ range over names and $P,Q$ over agents. The input binds $x$ only in $P$, and restriction binds $a$ in $P$. Agents are identified up to renaming bound names without capturing free occurrences. Write $\operatorname{fn}(P)$ for the names with a free occurrence in $P$.

A transition residual pairs an action $\alpha$ with an agent $P'$ called the derivative. Actions have four forms: free output $\overline{a}b$, bound output $\overline{a}(\nu b)b$, input $ab$ carrying the received name $b$ on subject $a$, and the silent action $\tau$. The bound-name set $\operatorname{bn}(\alpha)$ is $\{b\}$ for bound output and empty for the other three forms. Bound-output residuals are identified up to capture-avoiding renaming of $b$ in its binding occurrence, the transmitted object, and the derivative, with the subject $a$ unchanged. In particular, if $c\notin\{a,b\}\cup\operatorname{fn}(P')$, the pairs $(\overline{a}(\nu b)b,P')$ and $(\overline{a}(\nu c)c,P'[b:=c])$ represent the same residual, where $P'[b:=c]$ replaces free occurrences of $b$ by $c$ without capture. The syntax does not specify which residuals an agent can reach.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §2.1, p. 3 (names and capture-avoiding substitution); §2.5, Definition 2.8, p. 9 (bound names of psi-calculus actions, specialized to Pi actions); §3.1, p. 15 (π-calculus fragment and action forms); §6.1, Definition 6.1, p. 39 (binding in output residuals).
