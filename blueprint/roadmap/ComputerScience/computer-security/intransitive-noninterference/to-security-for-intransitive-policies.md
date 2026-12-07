# TO-security for intransitive information flow policies

TO-security, van der Meyden's semantics for intransitive noninterference, requires each domain's observation to depend only on what the domains allowed to interfere with it have actually observed and transmitted, as recorded by their views.

**Policies and machines.** A *noninterference policy* is a reflexive relation $\rightarrowtail \subseteq D \times D$ on a set $D$ of security domains, possibly not transitive; $u \rightarrowtail v$ means that $u$ may interfere with $v$. A *(state-observed) machine* is $M = \langle S, s_0, A, \mathrm{step}, \mathrm{obs}, \mathrm{dom} \rangle$ with states $S$, initial state $s_0$, actions $A$, a deterministic transition function $\mathrm{step} \colon S \times A \to S$, an observation function $\mathrm{obs} \colon S \times D \to O$ (written $\mathrm{obs}_u(s)$) and a domain assignment $\mathrm{dom} \colon A \to D$. Write $s \cdot \alpha$ for the state reached from $s$ by the action sequence $\alpha \in A^*$. $M$ is *finite-state* if $S$, $A$, $D$ and $O$ are finite.

**Views.** With the absorptive concatenation $\sigma \hat{\cdot} x = \sigma$ if $x$ is the last element of $\sigma$ and $\sigma \cdot x$ otherwise, the *view* of domain $u$ is

$$
\mathrm{view}_u(\epsilon) = \mathrm{obs}_u(s_0), \qquad \mathrm{view}_u(\alpha a) = (\mathrm{view}_u(\alpha) \cdot b)\ \hat{\cdot}\ \mathrm{obs}_u(s_0 \cdot \alpha a),
$$

where $b = a$ if $\mathrm{dom}(a) = u$ and $b = \epsilon$ otherwise: the record of $u$'s own actions and its observations with stuttering removed. This is the view of Eggert's thesis (Section 2.5), with the observation made after the last action. Van der Meyden's ESORICS 2007 paper (Section 2), the extended version cited below (Section 2.6) and his preliminary report (Section 2) print $\mathrm{obs}_u(s_0 \cdot \alpha)$ in place of $\mathrm{obs}_u(s_0 \cdot \alpha a)$ as the last observation; with that reading the observation made after the last action would never enter the view. The worked example of the preliminary report (Example 1 there) also places the observation after each action: it expands $\mathrm{view}_{D_1}(h_1 h_2 d_1 d_2)$ as $\mathrm{obs}_{D_1}(\epsilon) \circ \mathrm{obs}_{D_1}(h_1) \circ \mathrm{obs}_{D_1}(h_1 h_2) \circ d_1 \circ \mathrm{obs}_{D_1}(h_1 h_2 d_1) \circ \mathrm{obs}_{D_1}(h_1 h_2 d_1 d_2)$, with the observation after each action.

**Transmitted information.** Define $\mathrm{to}_u(\epsilon) = \mathrm{obs}_u(s_0)$ and

$$
\mathrm{to}_u(\alpha a) = \begin{cases} \mathrm{to}_u(\alpha) & \text{if } \mathrm{dom}(a) \not\rightarrowtail u, \\ (\mathrm{to}_u(\alpha), \mathrm{view}_{\mathrm{dom}(a)}(\alpha), a) & \text{otherwise.} \end{cases}
$$

**Definition.** $M$ is *TO-secure* with respect to $\rightarrowtail$ if for all domains $u \in D$ and all $\alpha, \alpha' \in A^*$ with $\mathrm{to}_u(\alpha) = \mathrm{to}_u(\alpha')$ we have $\mathrm{obs}_u(s_0 \cdot \alpha) = \mathrm{obs}_u(s_0 \cdot \alpha')$.

The definitions of TA- and TO-security are due to van der Meyden (Definitions 3 and 4 in Section 3 of his ESORICS 2007 paper).

## Depends on

None.

## Proof depends on

None.

## Expansion

The notions are related by the chain: P-security implies TO-security implies ITO-security implies TA-security implies Haigh and Young's IP-security (via the intransitive purge), and none of the converses holds (Section 3.7 of Eggert's thesis, which states the chain with all implications strict; Theorem 1 of van der Meyden's ESORICS 2007 paper proves that P-security implies TO-security, TO-security implies TA-security, and TA-security implies IP-security; see also the end of Section 2.7 of the extended version, with the counterexamples of Figures 5–8). So TO-security is strictly stronger than TA-security, whose function $\mathrm{ta}$ lets an action transmit everything its domain *may* know, while $\mathrm{to}$ lets it transmit only what its domain has actually observed, its view; for transitive policies all these notions coincide. The motivating example is a downgrader policy $H \rightarrowtail D \rightarrowtail L$ in which $L$ learns about an action of $H$ only after $D$ acts, but $D$ itself never observes anything: the system is TA-secure, since $D$ may know the secret, yet not TO-secure (Figure 7 of the extended version). Van der Meyden's characterization (Proposition 1 in Section 3 of his ESORICS 2007 paper; Lemma 3.6.4 of Eggert's thesis; Proposition 1 of the extended version) uses the [purge](../information-flow/purge.md) $\mathrm{purge}_u(\alpha)$, the subsequence of the actions $a$ of $\alpha$ with $\mathrm{dom}(a) \rightarrowtail u$ (Section 2.3 of the extended version), not the intransitive purge: $M$ is TO-secure iff for all $u$ and all $\alpha, \alpha'$ with $\mathrm{purge}_u(\alpha) = \mathrm{purge}_u(\alpha')$ and $\mathrm{tview}_v(\alpha) = \mathrm{tview}_v(\alpha')$ for every $v \ne u$ with $v \rightarrowtail u$, where the transmitted view $\mathrm{tview}_v(\alpha)$ is the longest prefix of $\mathrm{view}_v(\alpha)$ ending in an action of $v$, we have $\mathrm{obs}_u(s_0 \cdot \alpha) = \mathrm{obs}_u(s_0 \cdot \alpha')$.

## Sources

- Sebastian Eggert, Ron van der Meyden, Henning Schnoor and Thomas Wilke, "The Complexity of Intransitive Noninterference", in *2011 IEEE Symposium on Security and Privacy (S&P 2011)*, IEEE Computer Society, 2011, pp. 196–211, <https://doi.org/10.1109/SP.2011.30>; read as the extended version arXiv:1308.1204v1, "Complexity and Unwinding for Intransitive Noninterference", <https://arxiv.org/abs/1308.1204v1>: Sections 2.1 (noninterference policies), 2.2 (state-observed machine model), 2.3 (the purge function), 2.6 (views, the function to, the definition of TO-security and Proposition 1) and 2.7 (Figures 5–8 and the chain of implications at its end), in the numbering of that version.
- Ron van der Meyden, "What, Indeed, Is Intransitive Noninterference?", in *Computer Security – ESORICS 2007*, Lecture Notes in Computer Science 4734, Springer, 2007, pp. 235–250, <https://doi.org/10.1007/978-3-540-74835-9_16>: Section 2 (views), Definitions 3 and 4 (TA- and TO-security), Proposition 1 (the characterization of TO-security) and Theorem 1 (P-, TO-, TA- and IP-security in a chain of implications), all in Section 3.
- Sebastian Eggert, *Security via Noninterference: Analyzing Information Flows*, doctoral dissertation, Kiel University, 2014 (Kiel Computer Science Series 2014/7), read at <https://macau.uni-kiel.de/servlets/MCRFileNodeServlet/dissertation_derivate_00005763/diss-eggert.pdf>: Section 2.5 (views), Lemma 3.6.4 (the characterization of TO-security) and Section 3.7 (the chain of implications, all strict).
- Ron van der Meyden, "What, Indeed, is Intransitive Noninterference? (Preliminary Report)", University of New South Wales, read at <https://cgi.cse.unsw.edu.au/~meyden/research/rw2.pdf>: Section 2 (the definition of views and Example 1).
