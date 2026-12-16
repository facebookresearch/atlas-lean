# Critical probability for ideal forward tracing with independent contact marks

On a probability space, let $D$ be measurable with mean-one gamma law (positive shape equal to
rate), or equal to one almost surely. Let the rate be $β ≥ 0$ and the finite infectious interval
run from $a$ to $b$, where $0 ≤ a ≤ b$. For each tracing probability $p ∈ [0,1]$, contacts have
mutually independent measurable Boolean marks with success probability $p$. The representative
mark (index zero) is independent of $D$. Its quarantine age $Q_p$ is measurable.

Write $R_0=β(b-a)$. At age $d$, pre-removal offspring are $β\max(0,\min(b,d)-a)$.
Their expectation at $d=D$ is $R_0^{\rm pre}$. For $R_{\rm pre}(p)$ use $d=\min(D,Q_p)$ for a
marked representative and $d=D$ otherwise. Then $0≤R_{\rm pre}(p)≤R_0^{\rm pre}$.
With residual fraction $c∈[0,1]$, the total means retain this fraction of the remaining offspring:
$R=R_0^{\rm pre}+c(R_0-R_0^{\rm pre})$ and $R_q=R_{\rm pre}(p)+c(R_0-R_{\rm pre}(p))$.
Thus $R_q=(1-c)R_{\rm pre}(p)+cR_0$. For $c<1$, $R_q<1$ iff $R_{\rm pre}(p)<(1-cR_0)/(1-c)$;
at $c=0$ this is $R_{\rm pre}(p)<1$.

Suppose that for each $p$ a marked representative is quarantined by age $a$ almost surely.
Its pre-removal offspring are then zero almost surely on that event, and
$R_{\rm pre}(p)=(1-p)R_0^{\rm pre}$. If $R_0^{\rm pre}≥1$, the least probability in $[0,1]$
with $R_{\rm pre}(p)=1$ is $p^*=1-1/R_0^{\rm pre}$; strict control holds exactly for $p>p^*$
under complete isolation.

## Sources

- D. Klinkenberg, C. Fraser and H. Heesterbeek, “The effectiveness of contact tracing in emerging epidemics”, PLoS ONE 1 (2006), e12, Introduction, The Model, and Single-step tracing without delays, https://doi.org/10.1371/journal.pone.0000012. The paper gives the decomposition and the ideal forward-tracing formula. It does not give the corrected strict inequality above as printed: that form rearranges its displayed decomposition. Its threshold analysis assumes pre-detection reproduction strictly above one; the equality case here is algebraic.
