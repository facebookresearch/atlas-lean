# Extend

Extend a rule on words of length `k+d` by shifting and taking the union over all full windows;
its outputs are offsets `0,…,d`. There are no selected positions before a full window fits.
This construction implements Shaw and Yu, Definition 2, with `q=d+1` and positive `k`.
