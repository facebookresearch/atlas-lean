# Persistence properties of file systems

A _persistence property_ is a condition on a history and an observation that holds after every permitted crash followed by recovery.

For this definition, fix a file system and configuration, a bounded disk size and block-value type, a type of execution histories including a chosen crash point, and a type of observations. Each history supplies the disk state at its crash point. A supplied predicate restricts the asynchronous disk model's legal crash outcomes for the selected file system and configuration; a supplied recovery relation and observation function determine recovered behavior and observable states. A candidate condition on histories and observations qualifies as a persistence property if and only if, for every history and every recovered disk obtainable from a permitted crash followed by recovery, it holds of that history and the recovered disk's observation. The definition specifies this classification for all candidate conditions, allowing history dependence to express persistence order. It concerns one crash followed by recovery, with no additional crashes during recovery.

## Remarks

The source's claims beyond the statement above. Pillai et al. (2014) ask, among such questions, whether the file system makes rename() atomic [32] (§1). Their Table 1 lists properties such as appends to the same file and single-block overwrites. They argue that crash consistency at the application level hinges on these persistence properties (§2), which differ widely between file systems and even between configurations of one file system (§2.3).

## Sources

- T. S. Pillai, V. Chidambaram, R. Alagappan, S. Al-Kiswany, A. C. Arpaci-Dusseau and R. H. Arpaci-Dusseau, "All file systems are not created equal: on the complexity of crafting crash-consistent applications", *OSDI 2014* (motivation for the classifier; source of the observations quoted above).
