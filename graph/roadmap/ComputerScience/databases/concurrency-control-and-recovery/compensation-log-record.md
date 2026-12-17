# Compensation log records and their undo-next field

Let a log be a finite sequence of records, each carrying a transaction identifier and a positive integer log sequence number (LSN), with the LSNs strictly increasing in append order. An ordinary update record has the form $(s,t,p,d,u)$, where $s$ is its LSN, $t$ is its transaction identifier, $d$ and $u$ are descriptions of how to replay and reverse the update, and $p$ is its optional predecessor LSN. The predecessor LSN is the greatest LSN below $s$ of a record of $t$, or an absent value if there is no such record. Given an undo of this update with replay description $a$, the compensation log record appended for that undo is tagged as a compensation record and has fields $(s',t,p,a)$, where $s'$ is greater than every LSN already in the log. It contains replay information $a$ but no undo information. Its undo-next field is $p$: if the ordinary update record has no predecessor, the field is absent and names no earlier record.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Silberschatz, H. F. Korth, and S. Sudarshan, Database System Concepts, 7th ed., Chapter 19 companion slides, slides 19.61, 19.63, and 19.72. https://www.db-book.com/slides-dir/PDF-dir/ch19.pdf
