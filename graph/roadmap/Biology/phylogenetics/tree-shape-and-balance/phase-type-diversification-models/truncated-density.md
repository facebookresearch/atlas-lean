# Truncated first-event density

For rates $\lambda$ and $\mu$, the depth-$n$ density $f_n(t,T)$ of a tree $T$ at a real age $t$ is defined by recursion on $n$. First, $f_0(t,T)=0$. For a single tip,

$$f_{n+1}(t,\mathrm{tip})=N(t)+\int_{[0,t]}2\lambda\,N(s)\,E(t-s)\,f_n(t-s,\mathrm{tip})\,ds,$$

and for a tree $T$ whose root has age $x$ and subtrees $L$ and $R$,

$$f_{n+1}(t,T)=\lambda\,N(t-x)\,f_n(x,L)\,f_n(x,R)+\int_{[0,t-x]}2\lambda\,N(s)\,E(t-s)\,f_n(t-s,T)\,ds.$$

Here $N$ is the no-event factor, $E$ is the extinction probability of the linear birth–death process with these rates, and each integral is over the stated interval (empty when its right end is negative) with respect to Lebesgue measure.
