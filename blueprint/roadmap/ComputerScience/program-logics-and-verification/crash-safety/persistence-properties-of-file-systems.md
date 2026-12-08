# Persistence properties of file systems

A _persistence property_ of a file system is a guarantee about which states can be observed after a crash, for example that a rename is atomic (after a crash the name refers to either the old or the new file), that appends are persisted in order, or that an overwrite of a block is atomic.

For this definition, fix a file system and configuration, a bounded disk size and block-value type, a type of execution histories including a chosen crash point, and a type of observations. Each history supplies the disk state at its crash point. A supplied predicate restricts the asynchronous disk model's legal crash outcomes for the selected file system and configuration; a supplied recovery relation and observation function determine recovered behavior and observable states. A candidate condition on histories and observations qualifies as a persistence property if and only if, for every history and every recovered disk obtainable from a permitted crash followed by recovery, it holds of that history and the recovered disk's observation. The definition specifies this classification for all candidate conditions, allowing history dependence to express persistence order. It concerns one crash followed by recovery, with no additional crashes during recovery. The examples are motivating candidate conditions whose qualification depends on the selected file system and configuration.

## Expansion

Statement prerequisites:

- [A crash model of disks with volatile caches](the-asynchronous-disk-model-of-crash-hoare-logic.md)

## Sources

- T. S. Pillai, V. Chidambaram, R. Alagappan, S. Al-Kiswany, A. C. Arpaci-Dusseau and R. H. Arpaci-Dusseau, "All file systems are not created equal: on the complexity of crafting crash-consistent applications", *OSDI 2014*
