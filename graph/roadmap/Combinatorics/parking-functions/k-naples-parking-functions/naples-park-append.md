# Naples parking on concatenated lists

On spots $1,\dots,n$, run the $k$-Naples rule
from the initial occupied list on the first list of preferences. If it succeeds, run it on the
second list starting from the resulting occupied list. The final result is the same as running
on the concatenation, including failure if either run fails.
