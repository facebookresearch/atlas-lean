# Separator checks make relaxed reads select a subsequence

Fix a finite list of messages for one location, with distinct upper timestamp endpoints in a linearly ordered set. Each message carries either a letter from an alphabet $A$ or a separator $\#\notin A$. Consider a finite sequence of reads using only these messages. The reader starts with a view timestamp in the same ordered set; each read selects a message with endpoint at least the current view timestamp and sets the view timestamp to that endpoint. If there is a read returning $\#$ between each pair of successive reads returning letters of $A$, then the letter reads select distinct messages in strictly increasing endpoint order. In particular, the letters returned form a subsequence of the letters carried by the messages in endpoint order: deleting some positions without reordering yields exactly the returned sequence.

## Depends on

None.

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna and Viktor Vafeiadis, "The Decidability of Verification under PS 2.0", ESOP (2021), doi:10.1007/978-3-030-72019-3_1; arXiv:2007.09944v5, Section 1, pp. 1:1–1:2 (relaxed read and view update), and Section 3, proof of Theorem 3.1, pp. 1:11–1:12 (separator checks for indices and letters).
