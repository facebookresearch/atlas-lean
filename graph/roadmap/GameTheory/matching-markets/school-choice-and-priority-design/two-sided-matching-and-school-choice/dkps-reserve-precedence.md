# Reserve design and precedence order

At a school whose seats are filled one at a time in a fixed precedence order, processing a reserved seat later rather than earlier never decreases the number of reserve-eligible students admitted.

**Setting.** A school has $q\geq1$ seats, each labeled open or reserved, processed in a precedence order $\pi$, a sequence of $q$ labels. Applicants form a finite set ranked by a strict baseline priority (for example a lottery), and a subset of them is reserve-eligible. Seats are filled in the order $\pi$: an open seat goes to the highest-priority remaining applicant; a reserved seat goes to the highest-priority remaining reserve-eligible applicant, or, if none remains, to the highest-priority remaining applicant. Filling stops when seats or applicants run out. Let $R(\pi)$ be the number of reserve-eligible applicants admitted.

**Theorem (Dur, Kominers, Pathak and Sonmez 2018).** If $\pi'$ is obtained from $\pi$ by exchanging a reserved seat with the open seat immediately following it, then

$$ R(\pi')\geq R(\pi). $$

Consequently, moving reserved seats later in the precedence order, with the numbers of open and reserved seats fixed, weakly increases the number of reserve-eligible students admitted.

**Remarks.**

- At the two exchanged seats, suppose first that at least two applicants remain. If the highest-priority remaining applicant is not eligible, both orders admit the same pair; if she is eligible, the reserved-first order admits her and the next applicant overall, while the open-first order admits her and the next eligible applicant if there is one, otherwise the next remaining applicant. With at most one applicant left, both orders seat everyone who is left.
- In Boston's walk-zone design, processing walk-zone reserves first undid most of their intended effect.

## Depends on

None.

## Proof depends on

None.

## Sources

- U. Dur, S. D. Kominers, P. A. Pathak and T. Sonmez, Reserve Design: Unintended Consequences and the Demise of Boston's Walk Zones, Journal of Political Economy 126(6) (2018) 2457-2479: [doi:10.1086/699974](https://doi.org/10.1086/699974).
